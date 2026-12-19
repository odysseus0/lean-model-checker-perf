/-! # Counting only the timed search

Each checker times its own search; `start` and `stop` replace the two clock
reads so that the hardware counters cover the same window. The harness runs
the program under `perf stat --delay=-1 --control=fifo:CTL,ACK`, which
starts with the counters off, and names the two FIFOs in `LPB_PERF_CTL` and
`LPB_PERF_ACK`; `start` writes `enable` and `stop` writes `disable`, each
waiting for perf's `ack` (the protocol of perf-stat(1), `--control`). Run
without them, both are plain clock reads. -/

namespace Counters

/-- Send `cmd` to perf stat's control FIFO and wait for its acknowledgement. -/
def send (cmd : String) : IO Unit := do
  let some ctl ← IO.getEnv "LPB_PERF_CTL" | return
  let some ack ← IO.getEnv "LPB_PERF_ACK" | return
  let h ← IO.FS.Handle.mk ctl .append
  h.putStr s!"{cmd}\n"
  h.flush
  let a ← IO.FS.Handle.mk ack .read
  let reply ← a.getLine
  unless reply == "ack\n" do
    throw (IO.userError s!"perf control: expected ack after {cmd}, got {repr reply}")

/-- Switch the counters on, then read the clock: the start of the timed window. -/
def start : IO Nat := do
  send "enable"
  IO.monoNanosNow

/-- Read the clock, then switch the counters off: the end of the timed window. -/
def stop : IO Nat := do
  let t ← IO.monoNanosNow
  send "disable"
  return t

end Counters
