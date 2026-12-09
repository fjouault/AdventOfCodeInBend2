import Base
import ./Pair2.bend as Pair2
import ./Map.bend as Map

type Multimap<-A: Data> is Data: 
  Multimap{map: Map<&2, +List<A>>}

def new(-A: Data)->Multimap<A>:
  Multimap{Map.new(&2, +List<A>)}

def show(
  ~A: Data,
  ~A.show: A->String
  self: Multimap<A>,
)->String:
  match self: 
    case Multimap{map}:
      "Multimap{"++List.show(
        &2,
        Pair2.Pair2(String, +List<A>),
        Pair2.show(
          String,
          +List<A>,
          x=>x,
          List.show(&2,A,A.show)
        ),
        Map.to_list(
          &2,
          +List<A>,
          map
        )
      )++"}"

def get(
  -A: Data,
  self: Multimap<A>,
  key: String
)->+List<A>:
  match self:
    case Multimap{map}:
      Map.get2(
        +List<A>,
        map,
        [],
        key
      )

def add(
  -A: Data,
  self: Multimap<A>,
  +key: String,
  value: A
)->Multimap<A>:
  match self:
    case Multimap{+map}:
      Multimap{
        Map.set(
          &2,
          +List<A>,
          map,
          key,
          value<>get(
            A,
            self,
            key
          )
        )
      }

def nested_values(
  -A: Data,
  self: Multimap<A>
)->+List<+List<A>>:
  match self:
    case Multimap{map}:
      Map.values(
        &2,
        +List<A>,
        map
      )

def map_nested_values(
  ~A: Data,
  ~B: Data,
  ~f: +List<A>->+List<B>,
  self: Multimap<A>,
)->Multimap<B>:
  match self:
    case Multimap{map}:
      Multimap{
        Map.map_values(
          +List<A>,
          +List<B>
          f,
          map
        )
      }

def sort_nested_values(
  ~A: Data,
  ~A.is_le: A->A->Bool,
  self: Multimap<A> 
)->Multimap<A>:
  map_nested_values(
    A,
    A,
    List.sort(A,A.is_le),
    self
  )