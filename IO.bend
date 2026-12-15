import Base
import ./lib.bend as L
import ./Maybe.bend as Maybe

def assert(
  ~A: Data, ~A.show: A->String,
  A.is_eq: A->A->Bool, +case_name: String,
  +actual: A, +expected: A
)->IO(Unit):
  L.If(
    IO(Unit),
    A.is_eq(actual, expected),
    _=>IO.print(
      case_name++": "++A.show(actual)
    )
    _=>IO.print_err(
      "error on "++case_name++": "++
      "expected "++A.show(expected)++
      " but got "++A.show(actual)
    )
  )

def assert_nat(
  case_name: String, actual: Nat,
  expected: Nat
)->IO(Unit):
  assert(
    Nat,Nat.show,Nat.is_eq,
    case_name,actual,expected
  )

def assert_mnat(
  case_name: String, actual: Maybe<&2, Nat>,
  expected: Maybe<&2, Nat>
)->IO(Unit):
  assert(
    Maybe<&2, Nat>,
    Maybe.show(&2, Nat, Nat.show),
    Maybe.is_eq(Nat, Nat.is_eq)
    case_name,actual,expected
  )

def assert_u32(
  case_name: String, actual: U32,
  expected: U32
)->IO(Unit):
  assert(
    U32,U32.show,U32.is_eq,
    case_name,actual,expected
  )