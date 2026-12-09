import Base

def MyResult(A: Data)->Data:
  Result<&2,&2,String,A>

def bind(
  A: Data,
  B: Data,
  r: MyResult(A),
  f: A->MyResult(B)
)->MyResult(B):
  Result.bind(&2,&2,String,A,B,r,f)

def pure(A: Data, x: A)->MyResult(A):
  Result.pure(&2,&2,String,A,x)

def map(
  A: Data,
  B: Data,
  f: A->B,
  self: MyResult(A)
)->MyResult(B):
  Result.map(&2,&2,String,A,B,f,self)

def map_err(
  A: Data,
  f: String->String,
  self: MyResult(A)
)->MyResult(A):
  match self:
    case Fail{error}:
      Fail{f(error)}
    case Done{value}:
      self

def show(
  A: Data,
  A.show: A->String,
  self: MyResult(A)
)->String:
  match self:
    case Fail{error}:
      "Fail{"++error++"}"
    case Done{value}:
      "Done{"++A.show(value)++"}"

def or_else(
  -A: Data,
  self: MyResult(A),
  f: String->MyResult(A)
)->MyResult(A):
  match self:
    case Fail{error}:
      f(error)
    case Done{value}:
      self

def s.show(
  ~A: Data,
  ~A.show: A->String,
  self: +List<MyResult(A)>
)->String:
  List.show(
    &2,
    MyResult(A),
    show(
      A
      A.show
    )
    self
  )