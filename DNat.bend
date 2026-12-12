import Base
import ./MyResult.bend as MyResult
import ./Nat.bend as Nat
import ./List.bend as List

def MyResult(-a: Quant,-A: Kind(a))->Kind(a):
  MyResult.MyResult(a,A)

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

def Bool.is_eq(a: Bool, b: Bool)->Bool:
  match a b:
    case False{} False{}:
      True{}
    case True{} True{}:
      True{}
    case _ _:
      False{}

def is_eq(a: DNat, b: DNat)->Bool:
  match a b:
    case DNat{neg, n} DNat{neg2, n2}:
        Bool.is_eq(neg,neg2)
      &&
        Nat.is_eq(n,n2)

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

def is_gt(a: DNat, b: DNat)->Bool:
  is_lt(b, a)

def plus(+a: Nat, b: DNat)->Nat:
  match b:
    case DNat{neg, +n}:
      Bool.pick(
        Nat,
        neg,
        (a - n:Nat)
        (a + n:Nat)
      )

def parse(s:String)->MyResult.MyResult(&2,DNat):
  match s:
    case SNil{}:
      Fail{"error parsing DNat from empty String"}
    case SCon{'+', cs}:
      do MyResult<&2,DNat>:
        n: Nat <- Nat.parser(cs)
        Done{DNat{False{},n}}
    case SCon{'-', cs}:
      do MyResult<&2,DNat>:
        n: Nat <- Nat.parser(cs)
        Done{DNat{True{},n}}
    case _:
      do MyResult<&2,DNat>:
        n: Nat <- Nat.parser(s)
        Done{DNat{False{},n}}

def add(a: DNat, b: DNat)->DNat:
  match a b:
    case DNat{False{}, n} DNat{False{}, n2}:
      DNat{False{}, (n + n2:Nat)}
    case DNat{False{}, +n} DNat{True{}, +n2}:
      Bool.pick(
        DNat,
        Nat.is_ge(n,n2),
        DNat{False{}, (n - n2:Nat)},
        DNat{True{}, (n2 - n:Nat)}
      )
    case DNat{True{}, +n} DNat{False{}, +n2}:
      Bool.pick(
        DNat,
        Nat.is_ge(n,n2),
        DNat{True{}, (n - n2:Nat)},
        DNat{False{}, (n2 - n:Nat)}
      )
    case DNat{True{}, n} DNat{True{}, n2}:
      DNat{True{}, (n + n2:Nat)}

def s()->Data:
  +List<DNat>

def s.show(self: s)->String:
  List.tcshow(
    &2, DNat, show, self
  )

def sub(a: DNat, b: DNat)->DNat:
  add(a, neg(b))