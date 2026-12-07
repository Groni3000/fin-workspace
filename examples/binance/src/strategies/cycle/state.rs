/// What a run keeps track of. The position held is the portfolio's, not kept here.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct State {
    /// The first candle has come: the first phase has begun.
    pub started: bool,
    /// Phases over so far.
    pub phases: u32,
    /// The last cycle is over and nothing is held: the run can end.
    pub done: bool,
}
