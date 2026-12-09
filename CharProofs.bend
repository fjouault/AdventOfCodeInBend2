import Base
import Bool.bend as Bool

def BoolDisc(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def tf_absurd(-A: Type, x: {True{} == False{} : Bool}) -> A:
  e : Empty = %x : BoolDisc(_)
    Unit{}
  Empty.absurd(A, e)

law cmp_fin_inv:
  for ab: Bool
  for bb: Bool
  for t: Cmp
  for x: {True{} == Cmp.is_eq(Word.cmp.fin(ab, bb, t)) : Bool}
  {ab == bb : Bool}

def cmp_fin_inv(ab, bb, t, x):
  match ab bb t:
    case False{} False{} _:
      {==}
    case True{} True{} _:
      {==}
    case False{} True{} LT{}:
      tf_absurd({False{} == True{} : Bool}, x)
    case False{} True{} EQ{}:
      tf_absurd({False{} == True{} : Bool}, x)
    case False{} True{} GT{}:
      tf_absurd({False{} == True{} : Bool}, x)
    case True{} False{} LT{}:
      tf_absurd({True{} == False{} : Bool}, x)
    case True{} False{} EQ{}:
      tf_absurd({True{} == False{} : Bool}, x)
    case True{} False{} GT{}:
      tf_absurd({True{} == False{} : Bool}, x)

law cmp_fin_t:
  for ab: Bool
  for bb: Bool
  for t: Cmp
  for x: {True{} == Cmp.is_eq(Word.cmp.fin(ab, bb, t)) : Bool}
  {True{} == Cmp.is_eq(t) : Bool}

def cmp_fin_t(ab, bb, t, x):
  match t:
    case LT{}:
      tf_absurd({True{} == False{} : Bool}, x)
    case EQ{}:
      {==}
    case GT{}:
      tf_absurd({True{} == False{} : Bool}, x)

law Word.is_eq.eq:
  for n: Nat
  for a: Word(n)
  for b: Word(n)
  for x: {True{} == Cmp.is_eq(Word.cmp(n,a,b)):Bool}
  {a==b:Word(n)}

def Word.is_eq.eq(n,a,b,x):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n++p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +y = x
          %cmp_fin_inv(ab, bb, Word.cmp(p, at, bt), y) : {WCon{ab, at} == WCon{_, bt} : Word.Con<p>}
          %Word.is_eq.eq(p, at, bt, cmp_fin_t(ab, bb, Word.cmp(p, at, bt), y)) : {WCon{ab, at} == WCon{ab, _} : Word.Con<p>}
          {==}

law U32.is_eq.eq:
  for a: U32
  for b: U32
  for x: {True{} == U32.is_eq(a,b):Bool}
  {a==b:U32}

def U32.is_eq.eq(a,b,x):
  match a b:
    case U32{data} U32{data2}:
      %Word.is_eq.eq(32n,data,data2,x) : {U32{data} == U32{_} : U32}
      {==}

law is_eq.eq:
  for char: Char
  for char1: Char
  for x: {True{} == Char.is_eq(char, char1) : Bool}
  {char == char1 : Char}

def is_eq.eq(char, char1, x):
  match char:
    case Chr{code}:
      match char1:
        case Chr{code1}:
          %U32.is_eq.eq(code,code1,x) : {Chr{code} == Chr{_} : Char}
          {==}
