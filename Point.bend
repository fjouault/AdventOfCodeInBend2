import Base
import ./DNat.bend as DNat
import ./List.bend as List

type Point is Data:
  Point{x: Nat, y: Nat}

def new(x:Nat,y:Nat)->Point:
  Point{x,y}

def show(self:Point)->String:
  match self:
    case Point{x, y}:
      "Point{"++Nat.show(x)++","++Nat.show(y)++"}"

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