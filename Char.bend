import Base

def is_ge(a: Char, b: Char) -> Bool:
  match a b:
    case Chr{codea} Chr{codeb}:
      U32.is_ge(codea, codeb)

def is_le(a: Char, b: Char) -> Bool:
  match a b:
    case Chr{codea} Chr{codeb}:
      U32.is_le(codea, codeb)

law Char.is_eq.eq:
  for char: Char
  for char1: Char
  for x: {True{} == Char.is_eq(char, char1) : Bool}
  {char == char1 : Char}

def Char.is_eq.eq(char, char1, x):
  match char:
    case Chr{code}:
      match char1:
        case Chr{code1}:
          ?TODO
