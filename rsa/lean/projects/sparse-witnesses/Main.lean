import Scanner
import Trial

def main (args : List String) : IO UInt32 := do
  match args with
  | ["all", arg] =>
    match arg.toInt? with
    | some n =>
      if n < 2 then
        IO.eprintln "Enter an integer at least 2."
        return 2
      IO.println s!"{n} = {String.intercalate " * " ((Trial.factorInt n).map toString)}"
      return 0
    | none =>
      IO.eprintln "Enter a decimal integer."
      return 2
  | [arg] =>
    match arg.toNat? with
    | some n =>
      if n < 2 then
        IO.eprintln "Enter an integer at least 2."
        return 2
      let run := SparseWitness.scan n
      match run.factor with
      | some d => IO.println s!"{n} = {d} * {n / d}  ({run.steps} squarings and {run.steps} GCDs)"
      | none => IO.println s!"No proper divisor in {run.steps} probes."
      return 0
    | none =>
      IO.eprintln "Enter a positive decimal integer."
      return 2
  | _ =>
    IO.eprintln "Usage: lean --run Main.lean [all] INTEGER"
    return 2
