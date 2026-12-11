import Base

type DNat is Data:
  DNat{neg:Bool,n:Nat}

def from_nat(a: Nat)->DNat:
  DNat{False{},a}

def zero()->DNat:
  DNat{False{},0n}

def one()->DNat:
  DNat{False{},1n}

def mone()->DNat:
  DNat{True{},1n}

def norm(self:DNat)->DNat:
  match self:
    case DNat{True{}, 0n}:
      zero
    case _:
      self

def neg(self:DNat)->DNat:
  match self:
    case DNat{_,0n}:
      zero
    case DNat{neg, n}:
      DNat{Bool.not(neg),n}

def show(self:DNat)->String:
  match self:
    case DNat{neg, n}:
      match neg:
        case False{}:
          "+"++Nat.show(n)
        case True{}:
          "-"++Nat.show(n)

def is_lt(a: DNat, b: DNat)->Bool:
  match a b:
    case DNat{_, 0n} DNat{_, 0n}:
      False{}
    case DNat{False{}, n} DNat{False{}, n2}:
      Nat.is_lt(n,n2)
    case DNat{False{}, n} DNat{True{}, n2}:
      False{}
    case DNat{True{}, n} DNat{False{}, n2}:
      True{}
    case DNat{True{}, n} DNat{True{}, n2}:
      Nat.is_lt(n2,n)

def plus(+a: Nat, b: DNat)->Nat:
  match b:
    case DNat{neg, +n}:
      Bool.pick(
        Nat,
        neg,
        (a - n:Nat)
        (a + n:Nat)
      )