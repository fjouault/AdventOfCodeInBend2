import Base

# Empty for True{…}, Unit for the others: refutes an equation between them.
def disc_True(x: Bool) -> Type:
  match x:
    case True{}:
      Empty
    case False{}:
      Unit