import Base
import ./Fin.bend as Fin

import bend-lawful-stdlib@0.1.0.0/src/vec.bend as Vec

def Fin(n: Nat)->Data:
  Fin.Fin(n)

def Vec(-A: Data, n: Nat)->Data:
  Vec.Vec(A, n)


def show(
  ~A: Data, ~A.show: A->String,
  n: Nat, xs: Vec(A, n)
)->String:
  match n:
    case 0n:
      ""
    case 1n+p:
      match xs:
        case Tuple{h, t}:
          A.show(h)++", "++show(
            A, A.show, p, t
          )

def vec_of_list(
  -A: Data, n: Nat, xs: +List<A>
) -> Maybe<&2, Vec(A, n)>:
  match n xs:
    case 0n Nil{}:
      Some{Unit{}}
    case 1n+p h <> t:
      Maybe.map(
        &2, Vec(A, p), Vec(A, n),
        t=>Tuple{h, t},
        vec_of_list(A, p, t)
      )
    case _ _:
      None{}

def get(
  -A: Data, n: Nat, xs: Vec(A,n),
  i: Fin(n)
)->A:
  match n:
    case 0n:
      match i:
    case 1n+p:
      match xs i:
        case Tuple{fst, snd} Fin.FZero{}:
          fst
        case Tuple{fst, snd} Fin.FSuc{pred}:
          get(A,p,snd,pred)

def set(
  -A: Data, n: Nat, xs: Vec(A, n),
  i: Fin(n), v: A
)->Vec(A, n):
  match n:
    case 0n:
      match i:
    case 1n+p:
      match xs i:
        case Tuple{fst, snd} Fin.FZero{}:
          Tuple{v, snd}
        case Tuple{fst, snd} Fin.FSuc{pred}:
          Tuple{
            fst,
            set(A, p, snd, pred, v)
          }

def replicate(
  -A: Data, n: Nat, +x: A
)->Vec(A, n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      Tuple{x, replicate(A, p, x)}