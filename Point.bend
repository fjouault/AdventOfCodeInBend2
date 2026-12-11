import Base
import ./DNat.bend as DNat
import ./List.bend as List
import ./Pair2.bend as Pair2

def Pair2(-A: Data, -B: Data)->Data:
  Pair2.Pair2(A, B)

type Point is Data:
  Point{x: Nat, y: Nat}

def new(x:Nat,y:Nat)->Point:
  Point{x,y}

def show(self:Point)->String:
  match self:
    case Point{x, y}:
      "Point{"++Nat.show(x)++","++Nat.show(y)++"}"

def is_eq(a: Point, b: Point)->Bool:
  match a b:
    case Point{x, y} Point{x2, y2}:
      Nat.is_eq(x,x2) && Nat.is_eq(y,y2)

def middle(a:Point,b:Point)->Point:
  match a b:
    case Point{x, y} Point{x2, y2}:
      Point{((x + x2)/2n:Nat),((y + y2)/2n:Nat)}

def plus(a:Point,dx:DNat.DNat,dy:DNat.DNat)->Point:
  match a dx dy:
    case Point{+x, +y} DNat.DNat{dxn,+dx} DNat.DNat{dyn,+dy}:
      Point{
        Bool.pick(
          Nat
          dxn
          (x - dx:Nat)
          (x + dx:Nat)
        ),
        Bool.pick(
          Nat
          dyn
          (y - dy:Nat)
          (y + dy:Nat)
        )
      }

def sub(a:Point,b:Point)->Point:
  match a b:
    case Point{x, y} Point{x2, y2}:
      Point{(x - x2:Nat),(y - y2:Nat)}

def add(a:Point,b:Point)->Point:
  match a b:
    case Point{x, y} Point{x2, y2}:
      Point{(x + x2:Nat),(y + y2:Nat)}

def s()->Data:
  +List<Point>

def s.show(self:s)->String:
  List.tcshow(
    &2,Point,show,self
  )

def List_zip_with(
  ~c: Quant, ~A: Data, ~B: Data, ~C: Kind(c),
  ~f: A->B->C, xs: +List<A>,
  ys: +List<B>
)->List<c,C>:
  match xs ys:
    case h <> t h2 <> t2:
      f(h,h2)<>List_zip_with(c,A,B,C,f,t,t2)
    case _ _:
      []    

def s.is_eq(a: s, b: s)->Bool:
  List.foldr(
    &2, Bool, Bool,
    Bool.and,
    List_zip_with(
      &2, Point, Point, Bool, is_eq, a, b
    ),
    True{}
  )
