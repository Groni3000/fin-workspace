/// What the strategy keeps track of as it runs: it changes with the events. What it holds is
/// the portfolio's to know, not kept here.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct State {
    /// The first candle has come: the first phase has begun.
    pub started: bool,
    /// Phases over so far.
    pub phases: u32,
    // ---------------------------------
    // New lines
    // ---------------------------------
    /// The last cycle is over and nothing is held: the run can end.
    pub done: bool,
    // --------------------------------
    // END
    // --------------------------------
}
