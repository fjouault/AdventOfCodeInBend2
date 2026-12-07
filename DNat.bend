import Base

type DNat is Data:
  DNat{neg:Bool,n:Nat}

def neg(self:DNat)->DNat:
  match self:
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