import Base

type DNat is Data:
  DNat{neg:Bool,n:Nat}

def zero()->DNat:
  DNat{False{},0n}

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