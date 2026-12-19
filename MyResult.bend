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

def s(-a: Quant, -A: Kind(a))->Kind(a):
  List<a,MyResult(a,A)>

def s.show(
  ~a: Quant,
  ~A: Kind(a),
  ~A.show: A->String,
  self: s(a,A)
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

def s.map2.go(
  ~A: Data,
  ~B: Data,
  ~f: A->MyResult(&2,B),
  xs: +List<A>,
  y: MyResult(&2,B),
  acc: +List<B>,
)->MyResult(&2,+List<B>):
  match xs:
    case []:
      match y:
        case Fail{error}:
          y
        case Done{value}:
          Done{
            List.reverse(&2,B,value<>acc)
          }
    case h <> t:
      match y:
        case Fail{error}:
          # TODO: is it normal that y is accepted here?
          y
        case Done{value}:
          s.map2.go(A,B,f,t,f(h),value<>acc)

def s.map2(
  ~A: Data,
  ~B: Data,
  ~f: A->MyResult(&2,B),
  xs: +List<A>
)->MyResult(&2,+List<B>):
  match xs:
    case []:
      Done{[]}
    case h <> t:
      s.map2.go(A,B,f,t,f(h),[])

def s.map_with.go(
  ~E: Data,
  ~A: E->Data,
  ~B: E->Data,
  ~f: @e:E->A(e)->MyResult(&2,B(e)),
  +e: E,
  xs: +List<A(e)>,
  y: MyResult(&2,B(e)),
  acc: +List<B(e)>,
)->MyResult(&2,+List<B(e)>):
  match xs:
    case []:
      match y:
        case Fail{error}:
          y
        case Done{value}:
          Done{
            List.reverse(&2,B(e),value<>acc)
          }
    case h <> t:
      match y:
        case Fail{error}:
          # TODO: is it normal that y is accepted here?
          y
        case Done{value}:
          s.map_with.go(
            E,A,B,f,e,t,f(e,h),value<>acc
          )

def s.map_with(
  ~E: Data,
  ~A: E->Data,
  ~B: E->Data,
  ~f: @e:E->A(e)->MyResult(&2,B(e)),
  +e: E,
  xs: +List<A(e)>
)->MyResult(&2,+List<B(e)>):
  match xs:
    case []:
      Done{[]}
    case h <> t:
      s.map_with.go(
        E,A,B,f,e,t,f(e,h),[])

def default(
  -a: Quant,
  -A: Kind(a),
  m: MyResult(a,A),
  d: A
)->A:
  match m:
    case Fail{error}:
      d
    case Done{value}:
      value

def is_eq(
  -a: Quant, -A: Kind(a), A.is_eq: A->A->Bool,
  x: MyResult(a, A), y: MyResult(a, A)
)->Bool:
  match x y:
    case Fail{error} Fail{error2}:
      String.eq(error, error2)
    case Done{value} Done{value2}:
      A.is_eq(value, value2)
    case _ _:
      False{}