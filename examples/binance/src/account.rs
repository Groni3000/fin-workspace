//! The account as REST shows it, in our types: balances, open orders, and one order with its
//! trades.
//!
//! Balances are the account's, not the strategy's: dust, BNB for fees and funds moved in by hand
//! share it. They are never turned into positions; positions are our own fills.

use binance_sdk::errors::ConnectorError;
use binance_sdk::spot::rest_api::{
    GetAccountParams, GetAccountResponseBalancesInner, GetOpenOrdersParams,
    GetOpenOrdersResponseInner, GetOrderParams, GetOrderResponse, MyTradesParams,
    MyTradesResponseInner, RestApi,
};
use instrid::asset::Asset;
use instrid::instruments::Instrument;
use instrid::prelude::TradedInstrument;
use oms::OrderId;
use oms::fill::Fill;
use oms::symbols::VenueSymbols;
use tradeprim::Side;
use tradeprim::price::Price;
use tradeprim::quantity::Quantity;

use crate::instruments::{self, Listed};
use crate::orders::BoxError;
use crate::user_stream::{Fee, ParseError, Trade, decimal, invalid, non_zero, side, time};

/// Binance's error for an order it doesn't know.
const NO_SUCH_ORDER: i64 = -2013;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Balance {
    /// As Binance spells it.
    pub name: String,
    /// `None` for a name [`Asset`] can't hold: longer than 12 characters, or not ASCII
    /// (`币安人生` trades on Binance).
    pub asset: Option<Asset>,
    pub free: Quantity,
    /// Held by open orders.
    pub locked: Quantity,
}

/// Who placed an order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Owner {
    Us(OrderId),
    /// Its client id is not an [`OrderId`]: placed in Binance's app, say.
    Foreign(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpenOrder {
    /// As Binance spells it.
    pub symbol: String,
    /// `None` if the symbol isn't listed in [`instruments`].
    pub instrument: Option<Instrument>,
    pub owner: Owner,
    pub side: Side,
    /// As Binance names it: `LIMIT`, `STOP_LOSS_LIMIT`, …
    pub kind: String,
    pub quantity: Quantity,
    pub filled: Quantity,
    /// `None` for an order without one (a stop that turns into a market order).
    pub price: Option<Price>,
    pub status: String,
}

/// Where one of our orders stands.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OrderState {
    /// Binance's own id, which [`trades`] needs.
    pub venue_id: i64,
    /// As Binance names it: `NEW`, `PARTIALLY_FILLED`, `FILLED`, `EXPIRED`, …
    pub status: String,
    pub filled: Quantity,
}

pub fn balance(raw: &GetAccountResponseBalancesInner) -> Result<Balance, ParseError> {
    let name = field("asset", &raw.asset)?.clone();
    Ok(Balance {
        asset: asset(&name),
        free: decimal("free", field("free", &raw.free)?)?,
        locked: decimal("locked", field("locked", &raw.locked)?)?,
        name,
    })
}

pub fn open_order(
    raw: &GetOpenOrdersResponseInner,
    symbols: &impl VenueSymbols<Name = String>,
) -> Result<OpenOrder, ParseError> {
    let symbol = field("symbol", &raw.symbol)?.clone();
    let client_id = field("clientOrderId", &raw.client_order_id)?;
    let price: Price = decimal("price", field("price", &raw.price)?)?;
    Ok(OpenOrder {
        instrument: symbols.instrument(&symbol),
        owner: match client_id.parse() {
            Ok(id) => Owner::Us(id),
            Err(_) => Owner::Foreign(client_id.clone()),
        },
        side: side("side", field("side", &raw.side)?)?,
        kind: field("type", &raw.r#type)?.clone(),
        quantity: decimal("origQty", field("origQty", &raw.orig_qty)?)?,
        filled: decimal("executedQty", field("executedQty", &raw.executed_qty)?)?,
        price: (price != Price::from_str_unchecked("0")).then_some(price),
        status: field("status", &raw.status)?.clone(),
        symbol,
    })
}

pub fn order_state(raw: &GetOrderResponse) -> Result<OrderState, ParseError> {
    Ok(OrderState {
        venue_id: *field("orderId", &raw.order_id)?,
        status: field("status", &raw.status)?.clone(),
        filled: decimal("executedQty", field("executedQty", &raw.executed_qty)?)?,
    })
}

/// One trade of our order `order_id` on `listed`; `myTrades` doesn't say whose it is.
pub fn trade(
    raw: &MyTradesResponseInner,
    listed: &Listed,
    order_id: OrderId,
) -> Result<Trade, ParseError> {
    let symbol = field("symbol", &raw.symbol)?;
    if symbol != listed.symbol {
        return Err(invalid("symbol", symbol.clone()));
    }
    let side = match field("isBuyer", &raw.is_buyer)? {
        true => Side::Buy,
        false => Side::Sell,
    };
    let fill = Fill::new(
        order_id,
        time("time", *field("time", &raw.time)?)?,
        listed.instrument,
        side,
        non_zero("qty", field("qty", &raw.qty)?)?,
        decimal("price", field("price", &raw.price)?)?,
    );
    Ok(Trade {
        id: *field("id", &raw.id)?,
        fill,
        fee: Fee {
            amount: field("commission", &raw.commission)?.clone(),
            asset: field("commissionAsset", &raw.commission_asset)?.clone(),
        },
    })
}

/// The account's non-zero balances, by name.
pub async fn balances(client: &RestApi) -> Result<Vec<Balance>, BoxError> {
    let params = GetAccountParams::builder()
        .omit_zero_balances(true)
        .build()?;
    let account = client.get_account(params).await?.data().await?;
    let mut balances = account
        .balances
        .unwrap_or_default()
        .iter()
        .map(balance)
        .collect::<Result<Vec<_>, _>>()?;
    balances.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(balances)
}

pub async fn open_orders(
    client: &RestApi,
    symbols: &impl VenueSymbols<Name = String>,
) -> Result<Vec<OpenOrder>, BoxError> {
    let params = GetOpenOrdersParams::builder().build()?;
    let orders = client.get_open_orders(params).await?.data().await?;
    Ok(orders
        .iter()
        .map(|raw| open_order(raw, symbols))
        .collect::<Result<_, _>>()?)
}

/// Our order `id` on `listed`, or `None` if Binance doesn't know it.
pub async fn order(
    client: &RestApi,
    listed: &Listed,
    id: OrderId,
) -> Result<Option<OrderState>, BoxError> {
    let params = GetOrderParams::builder(listed.symbol.to_string())
        .orig_client_order_id(id.to_string())
        .build()?;
    match client.get_order(params).await {
        Ok(response) => Ok(Some(order_state(&response.data().await?)?)),
        Err(e) => match e.downcast_ref::<ConnectorError>() {
            Some(ConnectorError::BadRequestError {
                code: Some(NO_SUCH_ORDER),
                ..
            }) => Ok(None),
            _ => Err(e.into()),
        },
    }
}

/// The trades of our order `id` on `listed`, by Binance's id for it (see [`order`]).
pub async fn trades(
    client: &RestApi,
    listed: &Listed,
    id: OrderId,
    venue_id: i64,
) -> Result<Vec<Trade>, BoxError> {
    let params = MyTradesParams::builder(listed.symbol.to_string())
        .order_id(venue_id)
        .build()?;
    let raw = client.my_trades(params).await?.data().await?;
    Ok(raw
        .iter()
        .map(|t| trade(t, listed, id))
        .collect::<Result<_, _>>()?)
}

/// The asset of this name: as listed in [`instruments`] (EUR is a currency there), else crypto.
fn asset(name: &str) -> Option<Asset> {
    instruments::all()
        .iter()
        .flat_map(|l| [*l.instrument.base(), *l.instrument.price_quotation()])
        .find(|a| a.name() == name)
        .or_else(|| Asset::crypto(name).ok())
}

fn field<'a, T>(name: &'static str, value: &'a Option<T>) -> Result<&'a T, ParseError> {
    value.as_ref().ok_or(ParseError::Missing(name))
}
