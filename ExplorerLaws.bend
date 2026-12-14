import Base
import ./Set.bend as Set
import ./Explorer.bend as Explorer

def List.in(
  -A: Data, x: A, xs: +List<A>
)->Type:
  match xs:
    case []:
      Empty
    case h <> t:
      {x<>t==xs:+List<A>} | List.in(A, x, t)
  # Sigma<
  #   &2,&1,
  #   +List<A>,
  #   t=>
  #     {x<>t==xs:+List<A>} | List.in(A, x, t)>

# a path is valid when each action is one the STR offers at the config reached
def Valid(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  -c: String, q: +List<A>
)->Type:
  match q:
    case []:
      Unit
    case a <> t:
      List.in(A, a, Explorer.STR.actions(S,String,A,str,s,c)) &
      Valid(S, A, str, s, Explorer.STR.exec(S,String,A,str,s,c,a), t)

law shortestPath:
  for ~setHasAdd:
    @-st: Set -> @-x: String ->
    {True{} == Set.has2(Set.add(st, x), x) : Bool}
  for ~setAddSound:
    @-st: Set -> @-x: String -> @-y: String ->
    {True{} == Set.has2(Set.add(st, x), y) : Bool} ->
    ({y == x : String} | {True{} == Set.has2(st, y) : Bool})
  for ~setAddMono:
    @-st: Set -> @-x: String -> @-y: String ->
    {True{} == Set.has2(st, y) : Bool} ->
    {True{} == Set.has2(Set.add(st, x), y) : Bool}
  for ~setToList:
    @-st: Set -> @-y: String ->
    {True{} == Set.has2(st, y) : Bool} ->
    List.in(String, y, Set.to_list(st))
  for ~S: Data
  for ~A: Data
  for ~str: Explorer.STR<S,String,A>
  for ~accept: S->String->Bool
  for s: S
  for path: +List<A>
  for ret: Nat
  for fuel: Nat
  for config: String
  for configInitial: List.in(
    String, config,
    Explorer.STR.initial(S,String,A,str,s)
  )
  for notTrivial: {
    False{}==accept(s,config):Bool
  }
  for exploResult: {
    Some{ret} == Explorer.shortest_accept(
      S,A,str,
      accept,
      s,fuel
    ):Maybe<&2,Nat>
  }
  for shorterPath: {
    True{} == Nat.is_lt(
      List.length(&2,A,path),
      ret
    ):Bool
  }
  for validPath: Valid(S, A, str, s, config, path)
  {
    True{} != accept(s,Explorer.replay(
      S,A,str,
      #accept,
      config,path,s
    )):Bool
  }