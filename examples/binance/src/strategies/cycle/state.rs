/// What a run keeps track of. The position held is the portfolio's, not kept here.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct State {
    /// Candles seen so far.
    pub candles: u32,
}
