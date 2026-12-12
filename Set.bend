import Base
import ./Nat.bend as Nat
import ./Pair2.bend as Pair2
import ./String.bend as String
import ./List.bend as List

def show(set: Set()) -> String:
  List.tcshow(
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

def union(a: Set, b: Set)->Set:
  Set.from_list(
    List.append(
      &2,String,
      Set.to_list(a),Set.to_list(b)
    )
  )

def diff.go(b:String.s,a:Set)->Set:
  match b:
    case []:
      a
    case h <> t:
      diff.go(t,Set.del(a,h))

def diff(a: Set, b: Set)->Set:
  diff.go(Set.to_list(b),a)

def is_empty(set: Set()) -> Bool:
  Nat.is_eq(Set.size(set), 0n)
