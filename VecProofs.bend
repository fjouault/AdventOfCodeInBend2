import Base

import ./Vec.bend as Vec

law to_list.length:
  for -A: Data
  for n: Nat
  for xs: Vec.Vec(A, n)
  {n == List.length(
    &2, A,
    Vec.to_list(A, n, xs)
  ):Nat}

def to_list.length(A,n,xs):
  match n:
    case 0n:
      {==}
    case 1n+p:
      match xs:
        case Tuple{fst, snd}:
          %to_list.length(A, p,snd) : {1n+p == 1n+_ : Nat}
          {==}