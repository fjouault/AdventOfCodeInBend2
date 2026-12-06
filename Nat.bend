import Base

def parse(s: String) -> Nat:
  Maybe.default(&2, Nat, Nat.read(s), 0n)
