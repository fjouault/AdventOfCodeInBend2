import Base
import ./MyResult.bend as MyResult
import ./Maybe.bend as Maybe

def parse(s: String) -> Nat:
  Maybe.default(&2, Nat, Nat.read(s), 0n)

def parser(
  +s: String
)->MyResult.MyResult(&2,Nat):
  Maybe.ok_or(
    &2,&2,String,Nat,
    Nat.read(s)
    "failed to parse into Nat: "++String.quote(s)
  )

def s()->Data:
  +List<Nat>

def pred(n: Nat)->Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p