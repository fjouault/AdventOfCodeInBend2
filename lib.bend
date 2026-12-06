import Base

def If(-A: Type, c: Bool, t: Unit -> A, e: Unit -> A) -> A:
  match c:
    case False{}:
      e(Unit{})
    case True{}:
      t(Unit{})

law IfEqPick:
  for -A: Type
  for b: Bool
  for t: A
  for e: A
  {Bool.pick(A, b, t, e) == If(
    A,
    b,
    _ => t,
    _ => e
  ) : A}

def IfEqPick(A, b, t, e):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}
