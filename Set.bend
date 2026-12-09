import Base
import ./Nat.bend as Nat
import ./Pair2.bend as Pair2

def show(set: Set()) -> String:
  List.show(
    &2,
    String,
    s => s,
    List.sort(
      String,
      a => b => Nat.is_le(
        Nat.parse(a),
        Nat.parse(b)
      ),
      Set.to_list(set)
    )
  )

def has2(self:Set,key:String)->Bool:
  Pair.snd(Set,Bool,Set.has(self,key))

def intersection.go(a:+List<String>,+b:Set,+acc:Set)->Set:
  match a:
    case []:
      acc
    case +h <> t:
      intersection.go(t,b,
        Bool.pick(
          Set
          has2(b,h)
          Set.add(acc,h)
          acc
        )
      )
def intersection(a:Set,b:Set)->Set:
  intersection.go(Set.to_list(a),b,Set.new)

def is_empty(set: Set()) -> Bool:
  Nat.is_eq(Set.size(set), 0n)
