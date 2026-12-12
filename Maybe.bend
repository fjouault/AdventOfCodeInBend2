import Base

def or_else(
  a,
  A: Kind(a),
  m: Maybe<a,A>,
  f: Unit->Maybe<a,A>
)->Maybe<a,A>:
  match m:
    case None{}:
      f(Unit{})
    case Some{value}:
      Some{value}

def ok_or(
  a,
  b,
  A: Kind(a),
  B: Kind(b),
  self: Maybe<b, B>,
  err: A
)->Result<a,b,A,B>:
  match self:
    case None{}:
      Fail{err}
    case Some{value}:
      Done{value}

def s.show(
  ~A: Data,
  ~A.show: A->String,
  self: +List<Maybe<&2,A>>
)->String:
  List.show(
    &2,
    Maybe<&2,A>
    Maybe.show(
      &2
      A
      A.show
    )
    self
  )

def filter(
  A: Data,
  f: A->Bool,
  m: Maybe<&2,A>
)->Maybe<&2,A>:
  match m:
    case None{}:
      None{}
    case Some{+value}:
      Bool.pick(
        Maybe<&2,A>,
        f(value),
        m,
        None{}
      )

def is_eq(
  -A: Data, A.is_eq: A->A->Bool,
  x: Maybe<&2, A>, y: Maybe<&2, A>
)->Bool:
  match x y:
    case None{} None{}:
      True{}
    case Some{value} Some{value2}:
      A.is_eq(value, value2)
    case _ _:
      False{}