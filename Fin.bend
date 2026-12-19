import Base

law Fin:
  for n: Nat
  Data

type Fin.Con<-p: Nat> is Data:
  FZero{}
  FSuc{pred: Fin(p)}

def Fin(n):
  match n:
    case 0n:
      Empty
    case 1n+p:
      Fin.Con<p>

def to_nat(n: Nat, x: Fin(n))->Nat:
  match n:
    case 0n:
      match x:
    case 1n+p:
      match x:
        case FZero{}:
          0n
        case FSuc{pred}:
          1n+to_nat(p, pred)

def from_nat(
  n: Nat, x: Nat
)->Maybe<&2, Fin(n)>:
  match n:
    case 0n:
      None{}
    case 1n+p:
      match x:
        case 0n:
          Some{FZero{}}
        case 1n+p2:
          Maybe.map(
            &2, Fin(p), Fin(n),
            x=>FSuc{x},
            from_nat(p, p2)
          )

type Point<width: Nat,
              height: Nat> is Data:
  Point{x: Fin(width), y: Fin(height)}

def zero(n: Nat)->Fin(1n+n):
  FZero{}
