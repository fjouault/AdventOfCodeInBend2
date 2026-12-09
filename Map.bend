import Base
import ./Pair2.bend as Pair2
import List.bend as List

def get2(
  -A: Data,
  x: Map<&2, A>,
  d: A,
  key: String
) -> A:
  Pair.snd(Map<&2, A>, A, Map.get(A, d, x, key))

def has2(
  -A:Data
  x: Map<&2,A>
  key: String
)->Bool:
  Pair.snd(Map<&2, A>, Bool, Map.has(&2,A, x, key))

def map_values.go(
  ~A: Data,
  ~B: Data,
  ~f: A->B,
  self: +List<Pair2.Pair2(String,A)>,
  acc: +List<Pair2.Pair2(String,B)>
)->Map<&2,B>:
  match self:
    case []:
      Map.from_list(&2,B,acc)
    case h <> t:
      map_values.go(
        A,
        B,
        f
        t,
        Pair2.map_snd(String,A,B,f,h)<>acc
      )

def map_values(
  ~A: Data,
  ~B: Data,
  ~f:A->B,
  self: Map<&2,A>
)->Map<&2,B>:
  map_values.go(
    A,
    B,
    f,
    Map.to_list(&2,A,self),
    []
  )

def show(
  ~A: Data,
  ~A.show: A -> String,
  map: Map<&2, A>
) -> String:
  "Map{"++List.tcshow(
    &2,
    Pair2.Pair2(String,A),
    Pair2.show(String,A,x=>x,A.show),
    Map.to_list(&2, A, map)
  )++"}"