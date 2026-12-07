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
  instrs: Multimap<A>
)->+List<+List<A>>:
  match instrs:
    case Multimap{map}:
      Map.values(
        &2,
        +List<A>,
        map
      )