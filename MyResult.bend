import Base

def MyResult(a,-A: Kind(a))->Kind(a):
  Result<&2,a,String,A>

def bind(
  a,
  -A: Kind(a),
  -B: Kind(a),
  r: MyResult(a,A),
  f: A->MyResult(a,B)
)->MyResult(a,B):
  Result.bind(&2,a,String,A,B,r,f)

def pure(a, -A: Data, x: A)->MyResult(a,A):
  Result.pure(&2,a,String,A,x)

def map(
  a,
  -A: Kind(a),
  -B: Kind(a),
  f: A->B,
  self: MyResult(a,A)
)->MyResult(a,B):
  Result.map(&2,a,String,A,B,f,self)

def map_err(
  a,
  -A: Kind(a),
  f: String->String,
  self: MyResult(a,A)
)->MyResult(a,A):
  match self:
    case Fail{error}:
      Fail{f(error)}
    case Done{value}:
      self

def show(
  a,
  -A: Kind(a),
  A.show: A->String,
  self: MyResult(a,A)
)->String:
  match self:
    case Fail{error}:
      "Fail{"++error++"}"
    case Done{value}:
      "Done{"++A.show(value)++"}"

def or_else(
  a,
  -A: Kind(a),
  self: MyResult(a,A),
  f: String->MyResult(a,A)
)->MyResult(a,A):
  match self:
    case Fail{error}:
      f(error)
    case Done{value}:
      self

def s.show(
  ~a: Quant,
  ~A: Kind(a),
  ~A.show: A->String,
  self: List<a,MyResult(a,A)>
)->String:
  List.show(
    a,
    MyResult(a,A),
    show(
      a,
      A,
      A.show
    )
    self
  )