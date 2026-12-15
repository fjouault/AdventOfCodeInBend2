import Base
import ./Set.bend as Set
import ./List.bend as List

law setHasAdd:
  for st: Set
  for x: String
  {True{} == Set.has2(Set.add(st, x), x) : Bool}

law setAddSound:
  for st: Set
  for x: String
  for y: String
  for p: {True{} == Set.has2(Set.add(st, x), y) : Bool}
  ({y == x : String} | {True{} == Set.has2(st, y) : Bool})

law setAddMono:
  for st: Set
  for x: String
  for y: String
  for p: {True{} == Set.has2(st, y) : Bool}
  {True{} == Set.has2(Set.add(st, x), y) : Bool}

law setToList:
  for st: Set
  for y: String
  for p: {True{} == Set.has2(st, y) : Bool}
  List.in(String, y, Set.to_list(st))