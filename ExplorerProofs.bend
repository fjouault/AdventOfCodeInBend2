import Base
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

law shortestPath:
  for S: Data
  for A: Data
  for str: Explorer.STR<S,String,A>
  for accept: S->String->Bool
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
  {
    True{} != accept(s,Explorer.replay(
      S,A,str,
      #accept,
      config,path,s
    )):Bool
  }

def shortestPath(
  S,A,str,accept,s,path,ret,fuel,config,
  configInInitial,exploResuit,shorterPath, p
):
  ?a