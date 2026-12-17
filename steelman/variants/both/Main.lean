import Peterson

def main (args : List String) : IO UInt32 := do
  match args with
  | nStr :: _ =>
    match nStr.toNat? with
    | some n =>
      if n < 2 then
        IO.eprintln s!"Error: N must be >= 2 (got {n})"
        return 1
      let result := Peterson.check n
      IO.println result.toOutputLine
      return 0
    | none =>
      IO.eprintln s!"Error: invalid integer argument '{nStr}'"
      return 1
  | [] =>
    IO.eprintln "Usage: peterson <N> (where N >= 2)"
    return 1
