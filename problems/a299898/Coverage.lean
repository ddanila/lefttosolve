import ConeOverlap

namespace A299898

def Vec.sub (a b : Vec) : Vec :=
  ⟨a.x-b.x, a.y-b.y, a.z-b.z⟩

structure RowWitness where
  other : Option Nat
  dualFactor : ℤ
  witnessFactor : ℤ

structure BranchWitness where
  coneIndex : Nat
  rows : Fin 3 → RowWitness

structure RegionWitness where
  normal : Vec
  divider : Vec
  positive : BranchWitness
  negative : BranchWitness

def regions : List RegionWitness := [
  ⟨⟨-9, -7, -3⟩, ⟨0, 0, 0⟩,
    ⟨0, ![⟨(some 8), 2, 1⟩, ⟨(some 1), 1, 1⟩, ⟨(some 2), 2, 1⟩]⟩,
    ⟨0, ![⟨(some 8), 2, 1⟩, ⟨(some 1), 1, 1⟩, ⟨(some 2), 2, 1⟩]⟩⟩,
  ⟨⟨-9, -7, -2⟩, ⟨0, 0, 0⟩,
    ⟨1, ![⟨(some 9), 2, 1⟩, ⟨(some 3), 2, 1⟩, ⟨(some 0), 1, 1⟩]⟩,
    ⟨1, ![⟨(some 9), 2, 1⟩, ⟨(some 3), 2, 1⟩, ⟨(some 0), 1, 1⟩]⟩⟩,
  ⟨⟨-9, -5, -3⟩, ⟨0, 0, 0⟩,
    ⟨2, ![⟨(some 0), 2, 1⟩, ⟨(some 12), 2, 1⟩, ⟨(some 4), 1, 1⟩]⟩,
    ⟨2, ![⟨(some 0), 2, 1⟩, ⟨(some 12), 2, 1⟩, ⟨(some 4), 1, 1⟩]⟩⟩,
  ⟨⟨-9, -5, 2⟩, ⟨0, 0, 0⟩,
    ⟨3, ![⟨(some 10), 2, 1⟩, ⟨(some 1), 2, 1⟩, ⟨(some 5), 1, 1⟩]⟩,
    ⟨3, ![⟨(some 10), 2, 1⟩, ⟨(some 1), 2, 1⟩, ⟨(some 5), 1, 1⟩]⟩⟩,
  ⟨⟨-9, -4, -2⟩, ⟨0, 0, 0⟩,
    ⟨4, ![⟨(some 2), 1, 1⟩, ⟨(some 6), 2, 1⟩, ⟨(some 13), 2, 1⟩]⟩,
    ⟨4, ![⟨(some 2), 1, 1⟩, ⟨(some 6), 2, 1⟩, ⟨(some 13), 2, 1⟩]⟩⟩,
  ⟨⟨-9, -4, 3⟩, ⟨0, 0, 0⟩,
    ⟨5, ![⟨(some 11), 2, 1⟩, ⟨(some 3), 1, 1⟩, ⟨(some 7), 2, 1⟩]⟩,
    ⟨5, ![⟨(some 11), 2, 1⟩, ⟨(some 3), 1, 1⟩, ⟨(some 7), 2, 1⟩]⟩⟩,
  ⟨⟨-9, -2, 2⟩, ⟨0, 0, 0⟩,
    ⟨6, ![⟨(some 7), 1, 1⟩, ⟨(some 4), 2, 1⟩, ⟨(some 14), 2, 1⟩]⟩,
    ⟨6, ![⟨(some 7), 1, 1⟩, ⟨(some 4), 2, 1⟩, ⟨(some 14), 2, 1⟩]⟩⟩,
  ⟨⟨-9, -2, 3⟩, ⟨0, 0, 0⟩,
    ⟨7, ![⟨(some 5), 2, 1⟩, ⟨(some 15), 2, 1⟩, ⟨(some 6), 1, 1⟩]⟩,
    ⟨7, ![⟨(some 5), 2, 1⟩, ⟨(some 15), 2, 1⟩, ⟨(some 6), 1, 1⟩]⟩⟩,
  ⟨⟨-7, -9, -5⟩, ⟨0, 0, 0⟩,
    ⟨8, ![⟨(some 9), 1, 1⟩, ⟨(some 16), 2, 1⟩, ⟨(some 0), 2, 1⟩]⟩,
    ⟨8, ![⟨(some 9), 1, 1⟩, ⟨(some 16), 2, 1⟩, ⟨(some 0), 2, 1⟩]⟩⟩,
  ⟨⟨-7, -9, -4⟩, ⟨0, 0, 0⟩,
    ⟨9, ![⟨(some 17), 2, 1⟩, ⟨(some 8), 1, 1⟩, ⟨(some 1), 2, 1⟩]⟩,
    ⟨9, ![⟨(some 17), 2, 1⟩, ⟨(some 8), 1, 1⟩, ⟨(some 1), 2, 1⟩]⟩⟩,
  ⟨⟨-7, -5, 4⟩, ⟨0, 0, 0⟩,
    ⟨10, ![⟨(some 18), 2, 1⟩, ⟨(some 11), 1, 1⟩, ⟨(some 3), 2, 1⟩]⟩,
    ⟨10, ![⟨(some 18), 2, 1⟩, ⟨(some 11), 1, 1⟩, ⟨(some 3), 2, 1⟩]⟩⟩,
  ⟨⟨-7, -4, 5⟩, ⟨0, 0, 0⟩,
    ⟨11, ![⟨(some 10), 1, 1⟩, ⟨(some 20), 2, 1⟩, ⟨(some 5), 2, 1⟩]⟩,
    ⟨11, ![⟨(some 10), 1, 1⟩, ⟨(some 20), 2, 1⟩, ⟨(some 5), 2, 1⟩]⟩⟩,
  ⟨⟨-7, -3, -5⟩, ⟨0, 0, 0⟩,
    ⟨12, ![⟨(some 19), 2, 1⟩, ⟨(some 2), 2, 1⟩, ⟨(some 13), 1, 1⟩]⟩,
    ⟨12, ![⟨(some 19), 2, 1⟩, ⟨(some 2), 2, 1⟩, ⟨(some 13), 1, 1⟩]⟩⟩,
  ⟨⟨-7, -2, -4⟩, ⟨0, 0, 0⟩,
    ⟨13, ![⟨(some 12), 1, 1⟩, ⟨(some 21), 2, 1⟩, ⟨(some 4), 2, 1⟩]⟩,
    ⟨13, ![⟨(some 12), 1, 1⟩, ⟨(some 21), 2, 1⟩, ⟨(some 4), 2, 1⟩]⟩⟩,
  ⟨⟨-7, 2, 4⟩, ⟨0, 0, 0⟩,
    ⟨14, ![⟨(some 15), 1, 1⟩, ⟨(some 22), 2, 1⟩, ⟨(some 6), 2, 1⟩]⟩,
    ⟨14, ![⟨(some 15), 1, 1⟩, ⟨(some 22), 2, 1⟩, ⟨(some 6), 2, 1⟩]⟩⟩,
  ⟨⟨-7, 2, 5⟩, ⟨0, 0, 0⟩,
    ⟨15, ![⟨(some 23), 2, 1⟩, ⟨(some 7), 2, 1⟩, ⟨(some 14), 1, 1⟩]⟩,
    ⟨15, ![⟨(some 23), 2, 1⟩, ⟨(some 7), 2, 1⟩, ⟨(some 14), 1, 1⟩]⟩⟩,
  ⟨⟨-5, -9, -7⟩, ⟨0, 0, 0⟩,
    ⟨16, ![⟨(some 24), 1, 1⟩, ⟨(some 32), 2, 1⟩, ⟨(some 8), 2, 1⟩]⟩,
    ⟨16, ![⟨(some 24), 1, 1⟩, ⟨(some 32), 2, 1⟩, ⟨(some 8), 2, 1⟩]⟩⟩,
  ⟨⟨-5, -9, -2⟩, ⟨0, 0, 0⟩,
    ⟨17, ![⟨(some 25), 1, 1⟩, ⟨(some 9), 2, 1⟩, ⟨(some 18), 2, 1⟩]⟩,
    ⟨17, ![⟨(some 25), 1, 1⟩, ⟨(some 9), 2, 1⟩, ⟨(some 18), 2, 1⟩]⟩⟩,
  ⟨⟨-5, -7, 2⟩, ⟨0, 0, 0⟩,
    ⟨18, ![⟨(some 26), 1, 1⟩, ⟨(some 10), 2, 1⟩, ⟨(some 17), 2, 1⟩]⟩,
    ⟨18, ![⟨(some 26), 1, 1⟩, ⟨(some 10), 2, 1⟩, ⟨(some 17), 2, 1⟩]⟩⟩,
  ⟨⟨-5, -3, -7⟩, ⟨0, 0, 0⟩,
    ⟨19, ![⟨(some 33), 2, 1⟩, ⟨(some 27), 1, 1⟩, ⟨(some 12), 2, 1⟩]⟩,
    ⟨19, ![⟨(some 33), 2, 1⟩, ⟨(some 27), 1, 1⟩, ⟨(some 12), 2, 1⟩]⟩⟩,
  ⟨⟨-5, -2, 7⟩, ⟨0, 0, 0⟩,
    ⟨20, ![⟨(some 28), 1, 1⟩, ⟨(some 34), 2, 1⟩, ⟨(some 11), 2, 1⟩]⟩,
    ⟨20, ![⟨(some 28), 1, 1⟩, ⟨(some 34), 2, 1⟩, ⟨(some 11), 2, 1⟩]⟩⟩,
  ⟨⟨-5, 2, -2⟩, ⟨0, 0, 0⟩,
    ⟨21, ![⟨(some 29), 1, 1⟩, ⟨(some 13), 2, 1⟩, ⟨(some 22), 2, 1⟩]⟩,
    ⟨21, ![⟨(some 29), 1, 1⟩, ⟨(some 13), 2, 1⟩, ⟨(some 22), 2, 1⟩]⟩⟩,
  ⟨⟨-5, 4, 2⟩, ⟨0, 0, 0⟩,
    ⟨22, ![⟨(some 30), 1, 1⟩, ⟨(some 14), 2, 1⟩, ⟨(some 21), 2, 1⟩]⟩,
    ⟨22, ![⟨(some 30), 1, 1⟩, ⟨(some 14), 2, 1⟩, ⟨(some 21), 2, 1⟩]⟩⟩,
  ⟨⟨-5, 4, 7⟩, ⟨0, 0, 0⟩,
    ⟨23, ![⟨(some 35), 2, 1⟩, ⟨(some 31), 1, 1⟩, ⟨(some 15), 2, 1⟩]⟩,
    ⟨23, ![⟨(some 35), 2, 1⟩, ⟨(some 31), 1, 1⟩, ⟨(some 15), 2, 1⟩]⟩⟩,
  ⟨⟨-4, -9, -7⟩, ⟨0, 0, 0⟩,
    ⟨24, ![⟨(some 38), 2, 1⟩, ⟨(some 36), 2, 1⟩, ⟨(some 16), 1, 1⟩]⟩,
    ⟨24, ![⟨(some 38), 2, 1⟩, ⟨(some 36), 2, 1⟩, ⟨(some 16), 1, 1⟩]⟩⟩,
  ⟨⟨-4, -9, -2⟩, ⟨0, 0, 0⟩,
    ⟨25, ![⟨(some 37), 2, 1⟩, ⟨(some 26), 2, 1⟩, ⟨(some 17), 1, 1⟩]⟩,
    ⟨25, ![⟨(some 37), 2, 1⟩, ⟨(some 26), 2, 1⟩, ⟨(some 17), 1, 1⟩]⟩⟩,
  ⟨⟨-4, -7, 2⟩, ⟨0, 0, 0⟩,
    ⟨26, ![⟨(some 39), 2, 1⟩, ⟨(some 25), 2, 1⟩, ⟨(some 18), 1, 1⟩]⟩,
    ⟨26, ![⟨(some 39), 2, 1⟩, ⟨(some 25), 2, 1⟩, ⟨(some 18), 1, 1⟩]⟩⟩,
  ⟨⟨-4, -2, -7⟩, ⟨0, 0, 0⟩,
    ⟨27, ![⟨(some 40), 2, 1⟩, ⟨(some 42), 2, 1⟩, ⟨(some 19), 1, 1⟩]⟩,
    ⟨27, ![⟨(some 40), 2, 1⟩, ⟨(some 42), 2, 1⟩, ⟨(some 19), 1, 1⟩]⟩⟩,
  ⟨⟨-4, -2, 7⟩, ⟨0, 0, 0⟩,
    ⟨28, ![⟨(some 43), 2, 1⟩, ⟨(some 41), 2, 1⟩, ⟨(some 20), 1, 1⟩]⟩,
    ⟨28, ![⟨(some 43), 2, 1⟩, ⟨(some 41), 2, 1⟩, ⟨(some 20), 1, 1⟩]⟩⟩,
  ⟨⟨-4, 3, -2⟩, ⟨0, 0, 0⟩,
    ⟨29, ![⟨(some 44), 2, 1⟩, ⟨(some 30), 2, 1⟩, ⟨(some 21), 1, 1⟩]⟩,
    ⟨29, ![⟨(some 44), 2, 1⟩, ⟨(some 30), 2, 1⟩, ⟨(some 21), 1, 1⟩]⟩⟩,
  ⟨⟨-4, 5, 2⟩, ⟨0, 0, 0⟩,
    ⟨30, ![⟨(some 46), 2, 1⟩, ⟨(some 29), 2, 1⟩, ⟨(some 22), 1, 1⟩]⟩,
    ⟨30, ![⟨(some 46), 2, 1⟩, ⟨(some 29), 2, 1⟩, ⟨(some 22), 1, 1⟩]⟩⟩,
  ⟨⟨-4, 5, 7⟩, ⟨0, 0, 0⟩,
    ⟨31, ![⟨(some 45), 2, 1⟩, ⟨(some 47), 2, 1⟩, ⟨(some 23), 1, 1⟩]⟩,
    ⟨31, ![⟨(some 45), 2, 1⟩, ⟨(some 47), 2, 1⟩, ⟨(some 23), 1, 1⟩]⟩⟩,
  ⟨⟨-3, -7, -9⟩, ⟨0, 0, 0⟩,
    ⟨32, ![⟨(some 38), 1, 1⟩, ⟨(some 33), 2, 1⟩, ⟨(some 16), 2, 1⟩]⟩,
    ⟨32, ![⟨(some 38), 1, 1⟩, ⟨(some 33), 2, 1⟩, ⟨(some 16), 2, 1⟩]⟩⟩,
  ⟨⟨-3, -5, -9⟩, ⟨0, 0, 0⟩,
    ⟨33, ![⟨(some 40), 1, 1⟩, ⟨(some 32), 2, 1⟩, ⟨(some 19), 2, 1⟩]⟩,
    ⟨33, ![⟨(some 40), 1, 1⟩, ⟨(some 32), 2, 1⟩, ⟨(some 19), 2, 1⟩]⟩⟩,
  ⟨⟨-3, 2, 9⟩, ⟨0, 0, 0⟩,
    ⟨34, ![⟨(some 43), 1, 1⟩, ⟨(some 35), 2, 1⟩, ⟨(some 20), 2, 1⟩]⟩,
    ⟨34, ![⟨(some 43), 1, 1⟩, ⟨(some 35), 2, 1⟩, ⟨(some 20), 2, 1⟩]⟩⟩,
  ⟨⟨-3, 4, 9⟩, ⟨0, 0, 0⟩,
    ⟨35, ![⟨(some 45), 1, 1⟩, ⟨(some 34), 2, 1⟩, ⟨(some 23), 2, 1⟩]⟩,
    ⟨35, ![⟨(some 45), 1, 1⟩, ⟨(some 34), 2, 1⟩, ⟨(some 23), 2, 1⟩]⟩⟩,
  ⟨⟨-2, -9, -5⟩, ⟨0, 0, 0⟩,
    ⟨36, ![⟨(some 48), 2, 1⟩, ⟨(some 37), 1, 1⟩, ⟨(some 24), 2, 1⟩]⟩,
    ⟨36, ![⟨(some 48), 2, 1⟩, ⟨(some 37), 1, 1⟩, ⟨(some 24), 2, 1⟩]⟩⟩,
  ⟨⟨-2, -9, -4⟩, ⟨0, 0, 0⟩,
    ⟨37, ![⟨(some 49), 2, 1⟩, ⟨(some 25), 2, 1⟩, ⟨(some 36), 1, 1⟩]⟩,
    ⟨37, ![⟨(some 49), 2, 1⟩, ⟨(some 25), 2, 1⟩, ⟨(some 36), 1, 1⟩]⟩⟩,
  ⟨⟨-2, -7, -9⟩, ⟨0, 0, 0⟩,
    ⟨38, ![⟨(some 50), 2, 1⟩, ⟨(some 24), 2, 1⟩, ⟨(some 32), 1, 1⟩]⟩,
    ⟨38, ![⟨(some 50), 2, 1⟩, ⟨(some 24), 2, 1⟩, ⟨(some 32), 1, 1⟩]⟩⟩,
  ⟨⟨-2, -5, 4⟩, ⟨0, 0, 0⟩,
    ⟨39, ![⟨(some 51), 2, 1⟩, ⟨(some 26), 2, 1⟩, ⟨(some 41), 1, 1⟩]⟩,
    ⟨39, ![⟨(some 51), 2, 1⟩, ⟨(some 26), 2, 1⟩, ⟨(some 41), 1, 1⟩]⟩⟩,
  ⟨⟨-2, -4, -9⟩, ⟨0, 0, 0⟩,
    ⟨40, ![⟨(some 52), 2, 1⟩, ⟨(some 33), 1, 1⟩, ⟨(some 27), 2, 1⟩]⟩,
    ⟨40, ![⟨(some 52), 2, 1⟩, ⟨(some 33), 1, 1⟩, ⟨(some 27), 2, 1⟩]⟩⟩,
  ⟨⟨-2, -4, 5⟩, ⟨0, 0, 0⟩,
    ⟨41, ![⟨(some 53), 2, 1⟩, ⟨(some 39), 1, 1⟩, ⟨(some 28), 2, 1⟩]⟩,
    ⟨41, ![⟨(some 53), 2, 1⟩, ⟨(some 39), 1, 1⟩, ⟨(some 28), 2, 1⟩]⟩⟩,
  ⟨⟨-2, 2, -5⟩, ⟨0, 0, 0⟩,
    ⟨42, ![⟨(some 54), 2, 1⟩, ⟨(some 27), 2, 1⟩, ⟨(some 44), 1, 1⟩]⟩,
    ⟨42, ![⟨(some 54), 2, 1⟩, ⟨(some 27), 2, 1⟩, ⟨(some 44), 1, 1⟩]⟩⟩,
  ⟨⟨-2, 2, 9⟩, ⟨0, 0, 0⟩,
    ⟨43, ![⟨(some 55), 2, 1⟩, ⟨(some 28), 2, 1⟩, ⟨(some 34), 1, 1⟩]⟩,
    ⟨43, ![⟨(some 55), 2, 1⟩, ⟨(some 28), 2, 1⟩, ⟨(some 34), 1, 1⟩]⟩⟩,
  ⟨⟨-2, 3, -4⟩, ⟨0, 0, 0⟩,
    ⟨44, ![⟨(some 56), 2, 1⟩, ⟨(some 42), 1, 1⟩, ⟨(some 29), 2, 1⟩]⟩,
    ⟨44, ![⟨(some 56), 2, 1⟩, ⟨(some 42), 1, 1⟩, ⟨(some 29), 2, 1⟩]⟩⟩,
  ⟨⟨-2, 5, 9⟩, ⟨0, 0, 0⟩,
    ⟨45, ![⟨(some 57), 2, 1⟩, ⟨(some 35), 1, 1⟩, ⟨(some 31), 2, 1⟩]⟩,
    ⟨45, ![⟨(some 57), 2, 1⟩, ⟨(some 35), 1, 1⟩, ⟨(some 31), 2, 1⟩]⟩⟩,
  ⟨⟨-2, 7, 4⟩, ⟨0, 0, 0⟩,
    ⟨46, ![⟨(some 58), 2, 1⟩, ⟨(some 47), 1, 1⟩, ⟨(some 30), 2, 1⟩]⟩,
    ⟨46, ![⟨(some 58), 2, 1⟩, ⟨(some 47), 1, 1⟩, ⟨(some 30), 2, 1⟩]⟩⟩,
  ⟨⟨-2, 7, 5⟩, ⟨0, 0, 0⟩,
    ⟨47, ![⟨(some 59), 2, 1⟩, ⟨(some 31), 2, 1⟩, ⟨(some 46), 1, 1⟩]⟩,
    ⟨47, ![⟨(some 59), 2, 1⟩, ⟨(some 31), 2, 1⟩, ⟨(some 46), 1, 1⟩]⟩⟩,
  ⟨⟨2, -7, -5⟩, ⟨0, 0, 0⟩,
    ⟨48, ![⟨(some 49), 1, 1⟩, ⟨(some 64), 2, 1⟩, ⟨(some 36), 2, 1⟩]⟩,
    ⟨48, ![⟨(some 49), 1, 1⟩, ⟨(some 64), 2, 1⟩, ⟨(some 36), 2, 1⟩]⟩⟩,
  ⟨⟨2, -7, -4⟩, ⟨0, 0, 0⟩,
    ⟨49, ![⟨(some 65), 2, 1⟩, ⟨(some 48), 1, 1⟩, ⟨(some 37), 2, 1⟩]⟩,
    ⟨49, ![⟨(some 65), 2, 1⟩, ⟨(some 48), 1, 1⟩, ⟨(some 37), 2, 1⟩]⟩⟩,
  ⟨⟨2, -5, -9⟩, ⟨0, 0, 0⟩,
    ⟨50, ![⟨(some 64), 2, 1⟩, ⟨(some 60), 1, 1⟩, ⟨(some 38), 2, 1⟩]⟩,
    ⟨50, ![⟨(some 64), 2, 1⟩, ⟨(some 60), 1, 1⟩, ⟨(some 38), 2, 1⟩]⟩⟩,
  ⟨⟨2, -3, 4⟩, ⟨0, 0, 0⟩,
    ⟨51, ![⟨(some 66), 2, 1⟩, ⟨(some 53), 1, 1⟩, ⟨(some 39), 2, 1⟩]⟩,
    ⟨51, ![⟨(some 66), 2, 1⟩, ⟨(some 53), 1, 1⟩, ⟨(some 39), 2, 1⟩]⟩⟩,
  ⟨⟨2, -2, -9⟩, ⟨0, 0, 0⟩,
    ⟨52, ![⟨(some 61), 1, 1⟩, ⟨(some 67), 2, 1⟩, ⟨(some 40), 2, 1⟩]⟩,
    ⟨52, ![⟨(some 61), 1, 1⟩, ⟨(some 67), 2, 1⟩, ⟨(some 40), 2, 1⟩]⟩⟩,
  ⟨⟨2, -2, 5⟩, ⟨-105840, 0, 52920⟩,
    ⟨53, ![⟨(some 68), 2, 1⟩, ⟨(some 41), 2, 1⟩, ⟨none, 52920, 1⟩]⟩,
    ⟨54, ![⟨(some 68), 2, 1⟩, ⟨(some 51), 1, 1⟩, ⟨none, 52920, 1⟩]⟩⟩,
  ⟨⟨2, 4, -5⟩, ⟨0, 0, 0⟩,
    ⟨55, ![⟨(some 67), 2, 1⟩, ⟨(some 56), 1, 1⟩, ⟨(some 42), 2, 1⟩]⟩,
    ⟨55, ![⟨(some 67), 2, 1⟩, ⟨(some 56), 1, 1⟩, ⟨(some 42), 2, 1⟩]⟩⟩,
  ⟨⟨2, 4, 9⟩, ⟨0, 0, 0⟩,
    ⟨56, ![⟨(some 68), 2, 1⟩, ⟨(some 62), 1, 1⟩, ⟨(some 43), 2, 1⟩]⟩,
    ⟨56, ![⟨(some 68), 2, 1⟩, ⟨(some 62), 1, 1⟩, ⟨(some 43), 2, 1⟩]⟩⟩,
  ⟨⟨2, 5, -4⟩, ⟨0, 0, 0⟩,
    ⟨57, ![⟨(some 54), 1, 1⟩, ⟨(some 69), 2, 1⟩, ⟨(some 44), 2, 1⟩]⟩,
    ⟨57, ![⟨(some 54), 1, 1⟩, ⟨(some 69), 2, 1⟩, ⟨(some 44), 2, 1⟩]⟩⟩,
  ⟨⟨2, 7, 9⟩, ⟨0, 0, 0⟩,
    ⟨58, ![⟨(some 63), 1, 1⟩, ⟨(some 71), 2, 1⟩, ⟨(some 45), 2, 1⟩]⟩,
    ⟨58, ![⟨(some 63), 1, 1⟩, ⟨(some 71), 2, 1⟩, ⟨(some 45), 2, 1⟩]⟩⟩,
  ⟨⟨2, 9, 4⟩, ⟨0, 0, 0⟩,
    ⟨59, ![⟨(some 59), 1, 1⟩, ⟨(some 70), 2, 1⟩, ⟨(some 46), 2, 1⟩]⟩,
    ⟨59, ![⟨(some 59), 1, 1⟩, ⟨(some 70), 2, 1⟩, ⟨(some 46), 2, 1⟩]⟩⟩,
  ⟨⟨2, 9, 5⟩, ⟨0, 0, 0⟩,
    ⟨60, ![⟨(some 71), 2, 1⟩, ⟨(some 58), 1, 1⟩, ⟨(some 47), 2, 1⟩]⟩,
    ⟨60, ![⟨(some 71), 2, 1⟩, ⟨(some 58), 1, 1⟩, ⟨(some 47), 2, 1⟩]⟩⟩,
  ⟨⟨3, -4, -9⟩, ⟨0, 0, 0⟩,
    ⟨61, ![⟨(some 72), 2, 1⟩, ⟨(some 61), 2, 1⟩, ⟨(some 50), 1, 1⟩]⟩,
    ⟨61, ![⟨(some 72), 2, 1⟩, ⟨(some 61), 2, 1⟩, ⟨(some 50), 1, 1⟩]⟩⟩,
  ⟨⟨3, -2, -9⟩, ⟨0, 0, 0⟩,
    ⟨62, ![⟨(some 75), 2, 1⟩, ⟨(some 60), 2, 1⟩, ⟨(some 52), 1, 1⟩]⟩,
    ⟨62, ![⟨(some 75), 2, 1⟩, ⟨(some 60), 2, 1⟩, ⟨(some 52), 1, 1⟩]⟩⟩,
  ⟨⟨3, 5, 9⟩, ⟨0, 0, 0⟩,
    ⟨63, ![⟨(some 76), 2, 1⟩, ⟨(some 63), 2, 1⟩, ⟨(some 55), 1, 1⟩]⟩,
    ⟨63, ![⟨(some 76), 2, 1⟩, ⟨(some 63), 2, 1⟩, ⟨(some 55), 1, 1⟩]⟩⟩,
  ⟨⟨3, 7, 9⟩, ⟨0, 0, 0⟩,
    ⟨64, ![⟨(some 79), 2, 1⟩, ⟨(some 62), 2, 1⟩, ⟨(some 57), 1, 1⟩]⟩,
    ⟨64, ![⟨(some 79), 2, 1⟩, ⟨(some 62), 2, 1⟩, ⟨(some 57), 1, 1⟩]⟩⟩,
  ⟨⟨4, -5, -7⟩, ⟨0, 0, 0⟩,
    ⟨65, ![⟨(some 72), 1, 1⟩, ⟨(some 48), 2, 1⟩, ⟨(some 50), 2, 1⟩]⟩,
    ⟨65, ![⟨(some 72), 1, 1⟩, ⟨(some 48), 2, 1⟩, ⟨(some 50), 2, 1⟩]⟩⟩,
  ⟨⟨4, -5, -2⟩, ⟨0, 0, 0⟩,
    ⟨66, ![⟨(some 73), 1, 1⟩, ⟨(some 66), 2, 1⟩, ⟨(some 49), 2, 1⟩]⟩,
    ⟨66, ![⟨(some 73), 1, 1⟩, ⟨(some 66), 2, 1⟩, ⟨(some 49), 2, 1⟩]⟩⟩,
  ⟨⟨4, -3, 2⟩, ⟨0, 0, 0⟩,
    ⟨67, ![⟨(some 74), 1, 1⟩, ⟨(some 65), 2, 1⟩, ⟨(some 51), 2, 1⟩]⟩,
    ⟨67, ![⟨(some 74), 1, 1⟩, ⟨(some 65), 2, 1⟩, ⟨(some 51), 2, 1⟩]⟩⟩,
  ⟨⟨4, 2, -7⟩, ⟨0, 0, 0⟩,
    ⟨68, ![⟨(some 75), 1, 1⟩, ⟨(some 54), 2, 1⟩, ⟨(some 52), 2, 1⟩]⟩,
    ⟨68, ![⟨(some 75), 1, 1⟩, ⟨(some 54), 2, 1⟩, ⟨(some 52), 2, 1⟩]⟩⟩,
  ⟨⟨4, 2, 7⟩, ⟨-105840, 0, 52920⟩,
    ⟨69, ![⟨(some 53), 2, 1⟩, ⟨(some 55), 2, 1⟩, ⟨none, 52920, 1⟩]⟩,
    ⟨70, ![⟨(some 53), 2, 1⟩, ⟨(some 76), 1, 1⟩, ⟨none, 52920, 1⟩]⟩⟩,
  ⟨⟨4, 7, -2⟩, ⟨0, 0, 0⟩,
    ⟨71, ![⟨(some 77), 1, 1⟩, ⟨(some 70), 2, 1⟩, ⟨(some 56), 2, 1⟩]⟩,
    ⟨71, ![⟨(some 77), 1, 1⟩, ⟨(some 70), 2, 1⟩, ⟨(some 56), 2, 1⟩]⟩⟩,
  ⟨⟨4, 9, 2⟩, ⟨0, 0, 0⟩,
    ⟨72, ![⟨(some 78), 1, 1⟩, ⟨(some 69), 2, 1⟩, ⟨(some 58), 2, 1⟩]⟩,
    ⟨72, ![⟨(some 78), 1, 1⟩, ⟨(some 69), 2, 1⟩, ⟨(some 58), 2, 1⟩]⟩⟩,
  ⟨⟨4, 9, 7⟩, ⟨0, 0, 0⟩,
    ⟨73, ![⟨(some 79), 1, 1⟩, ⟨(some 59), 2, 1⟩, ⟨(some 57), 2, 1⟩]⟩,
    ⟨73, ![⟨(some 79), 1, 1⟩, ⟨(some 59), 2, 1⟩, ⟨(some 57), 2, 1⟩]⟩⟩,
  ⟨⟨5, -4, -7⟩, ⟨0, 0, 0⟩,
    ⟨74, ![⟨(some 80), 2, 1⟩, ⟨(some 64), 1, 1⟩, ⟨(some 60), 2, 1⟩]⟩,
    ⟨74, ![⟨(some 80), 2, 1⟩, ⟨(some 64), 1, 1⟩, ⟨(some 60), 2, 1⟩]⟩⟩,
  ⟨⟨5, -4, -2⟩, ⟨0, 0, 0⟩,
    ⟨75, ![⟨(some 74), 2, 1⟩, ⟨(some 81), 2, 1⟩, ⟨(some 65), 1, 1⟩]⟩,
    ⟨75, ![⟨(some 74), 2, 1⟩, ⟨(some 81), 2, 1⟩, ⟨(some 65), 1, 1⟩]⟩⟩,
  ⟨⟨5, -2, 2⟩, ⟨0, 0, 0⟩,
    ⟨76, ![⟨(some 73), 2, 1⟩, ⟨(some 82), 2, 1⟩, ⟨(some 66), 1, 1⟩]⟩,
    ⟨76, ![⟨(some 73), 2, 1⟩, ⟨(some 82), 2, 1⟩, ⟨(some 66), 1, 1⟩]⟩⟩,
  ⟨⟨5, 2, -7⟩, ⟨0, 0, 0⟩,
    ⟨77, ![⟨(some 84), 2, 1⟩, ⟨(some 61), 2, 1⟩, ⟨(some 67), 1, 1⟩]⟩,
    ⟨77, ![⟨(some 84), 2, 1⟩, ⟨(some 61), 2, 1⟩, ⟨(some 67), 1, 1⟩]⟩⟩,
  ⟨⟨5, 3, 7⟩, ⟨0, 0, 0⟩,
    ⟨78, ![⟨(some 83), 2, 1⟩, ⟨(some 68), 1, 1⟩, ⟨(some 62), 2, 1⟩]⟩,
    ⟨78, ![⟨(some 83), 2, 1⟩, ⟨(some 68), 1, 1⟩, ⟨(some 62), 2, 1⟩]⟩⟩,
  ⟨⟨5, 7, -2⟩, ⟨0, 0, 0⟩,
    ⟨79, ![⟨(some 78), 2, 1⟩, ⟨(some 85), 2, 1⟩, ⟨(some 69), 1, 1⟩]⟩,
    ⟨79, ![⟨(some 78), 2, 1⟩, ⟨(some 85), 2, 1⟩, ⟨(some 69), 1, 1⟩]⟩⟩,
  ⟨⟨5, 9, 2⟩, ⟨0, 0, 0⟩,
    ⟨80, ![⟨(some 77), 2, 1⟩, ⟨(some 86), 2, 1⟩, ⟨(some 70), 1, 1⟩]⟩,
    ⟨80, ![⟨(some 77), 2, 1⟩, ⟨(some 86), 2, 1⟩, ⟨(some 70), 1, 1⟩]⟩⟩,
  ⟨⟨5, 9, 7⟩, ⟨0, 0, 0⟩,
    ⟨81, ![⟨(some 87), 2, 1⟩, ⟨(some 63), 2, 1⟩, ⟨(some 71), 1, 1⟩]⟩,
    ⟨81, ![⟨(some 87), 2, 1⟩, ⟨(some 63), 2, 1⟩, ⟨(some 71), 1, 1⟩]⟩⟩,
  ⟨⟨7, -2, -5⟩, ⟨0, 0, 0⟩,
    ⟨82, ![⟨(some 81), 1, 1⟩, ⟨(some 88), 2, 1⟩, ⟨(some 72), 2, 1⟩]⟩,
    ⟨82, ![⟨(some 81), 1, 1⟩, ⟨(some 88), 2, 1⟩, ⟨(some 72), 2, 1⟩]⟩⟩,
  ⟨⟨7, -2, -4⟩, ⟨0, 0, 0⟩,
    ⟨83, ![⟨(some 89), 2, 1⟩, ⟨(some 73), 2, 1⟩, ⟨(some 80), 1, 1⟩]⟩,
    ⟨83, ![⟨(some 89), 2, 1⟩, ⟨(some 73), 2, 1⟩, ⟨(some 80), 1, 1⟩]⟩⟩,
  ⟨⟨7, 2, 4⟩, ⟨0, 0, 0⟩,
    ⟨84, ![⟨(some 91), 2, 1⟩, ⟨(some 74), 2, 1⟩, ⟨(some 83), 1, 1⟩]⟩,
    ⟨84, ![⟨(some 91), 2, 1⟩, ⟨(some 74), 2, 1⟩, ⟨(some 83), 1, 1⟩]⟩⟩,
  ⟨⟨7, 3, 5⟩, ⟨0, 0, 0⟩,
    ⟨85, ![⟨(some 82), 1, 1⟩, ⟨(some 93), 2, 1⟩, ⟨(some 76), 2, 1⟩]⟩,
    ⟨85, ![⟨(some 82), 1, 1⟩, ⟨(some 93), 2, 1⟩, ⟨(some 76), 2, 1⟩]⟩⟩,
  ⟨⟨7, 4, -5⟩, ⟨0, 0, 0⟩,
    ⟨86, ![⟨(some 90), 2, 1⟩, ⟨(some 75), 2, 1⟩, ⟨(some 85), 1, 1⟩]⟩,
    ⟨86, ![⟨(some 90), 2, 1⟩, ⟨(some 75), 2, 1⟩, ⟨(some 85), 1, 1⟩]⟩⟩,
  ⟨⟨7, 5, -4⟩, ⟨0, 0, 0⟩,
    ⟨87, ![⟨(some 92), 2, 1⟩, ⟨(some 84), 1, 1⟩, ⟨(some 77), 2, 1⟩]⟩,
    ⟨87, ![⟨(some 92), 2, 1⟩, ⟨(some 84), 1, 1⟩, ⟨(some 77), 2, 1⟩]⟩⟩,
  ⟨⟨7, 9, 4⟩, ⟨0, 0, 0⟩,
    ⟨88, ![⟨(some 94), 2, 1⟩, ⟨(some 87), 1, 1⟩, ⟨(some 78), 2, 1⟩]⟩,
    ⟨88, ![⟨(some 94), 2, 1⟩, ⟨(some 87), 1, 1⟩, ⟨(some 78), 2, 1⟩]⟩⟩,
  ⟨⟨7, 9, 5⟩, ⟨0, 0, 0⟩,
    ⟨89, ![⟨(some 95), 2, 1⟩, ⟨(some 79), 2, 1⟩, ⟨(some 86), 1, 1⟩]⟩,
    ⟨89, ![⟨(some 95), 2, 1⟩, ⟨(some 79), 2, 1⟩, ⟨(some 86), 1, 1⟩]⟩⟩,
  ⟨⟨9, 2, -3⟩, ⟨0, 0, 0⟩,
    ⟨90, ![⟨(some 89), 1, 1⟩, ⟨(some 80), 2, 1⟩, ⟨(some 90), 2, 1⟩]⟩,
    ⟨90, ![⟨(some 89), 1, 1⟩, ⟨(some 80), 2, 1⟩, ⟨(some 90), 2, 1⟩]⟩⟩,
  ⟨⟨9, 2, -2⟩, ⟨0, 0, 0⟩,
    ⟨91, ![⟨(some 81), 2, 1⟩, ⟨(some 91), 2, 1⟩, ⟨(some 88), 1, 1⟩]⟩,
    ⟨91, ![⟨(some 81), 2, 1⟩, ⟨(some 91), 2, 1⟩, ⟨(some 88), 1, 1⟩]⟩⟩,
  ⟨⟨9, 4, -3⟩, ⟨0, 0, 0⟩,
    ⟨92, ![⟨(some 88), 2, 1⟩, ⟨(some 92), 1, 1⟩, ⟨(some 84), 2, 1⟩]⟩,
    ⟨92, ![⟨(some 88), 2, 1⟩, ⟨(some 92), 1, 1⟩, ⟨(some 84), 2, 1⟩]⟩⟩,
  ⟨⟨9, 4, 2⟩, ⟨0, 0, 0⟩,
    ⟨93, ![⟨(some 82), 2, 1⟩, ⟨(some 89), 2, 1⟩, ⟨(some 93), 1, 1⟩]⟩,
    ⟨93, ![⟨(some 82), 2, 1⟩, ⟨(some 89), 2, 1⟩, ⟨(some 93), 1, 1⟩]⟩⟩,
  ⟨⟨9, 5, -2⟩, ⟨0, 0, 0⟩,
    ⟨94, ![⟨(some 90), 1, 1⟩, ⟨(some 94), 2, 1⟩, ⟨(some 85), 2, 1⟩]⟩,
    ⟨94, ![⟨(some 90), 1, 1⟩, ⟨(some 94), 2, 1⟩, ⟨(some 85), 2, 1⟩]⟩⟩,
  ⟨⟨9, 5, 3⟩, ⟨0, 0, 0⟩,
    ⟨95, ![⟨(some 91), 1, 1⟩, ⟨(some 83), 2, 1⟩, ⟨(some 95), 2, 1⟩]⟩,
    ⟨95, ![⟨(some 91), 1, 1⟩, ⟨(some 83), 2, 1⟩, ⟨(some 95), 2, 1⟩]⟩⟩,
  ⟨⟨9, 7, 2⟩, ⟨0, 0, 0⟩,
    ⟨96, ![⟨(some 95), 1, 1⟩, ⟨(some 92), 2, 1⟩, ⟨(some 86), 2, 1⟩]⟩,
    ⟨96, ![⟨(some 95), 1, 1⟩, ⟨(some 92), 2, 1⟩, ⟨(some 86), 2, 1⟩]⟩⟩,
  ⟨⟨9, 7, 3⟩, ⟨0, 0, 0⟩,
    ⟨97, ![⟨(some 93), 2, 1⟩, ⟨(some 94), 1, 1⟩, ⟨(some 87), 2, 1⟩]⟩,
    ⟨97, ![⟨(some 93), 2, 1⟩, ⟨(some 94), 1, 1⟩, ⟨(some 87), 2, 1⟩]⟩⟩
]

def comparisonRow (normal divider : Vec) (other : Option Nat) : Option Vec :=
  match other with
  | none => some divider
  | some i => regions[i]?.map fun region => normal.sub region.normal

def checkRow (normal divider dual : Vec) (r : RowWitness) : Bool :=
  match comparisonRow normal divider r.other with
  | none => false
  | some comparison => decide (0 < r.dualFactor ∧ 0 < r.witnessFactor ∧
      dual.scale r.dualFactor = comparison.scale r.witnessFactor)

def checkBranch (normal divider : Vec) (b : BranchWitness) : Bool :=
  match cones[b.coneIndex]? with
  | none => false
  | some c => (List.finRange 3).all fun i => checkRow normal divider (c.dual i) (b.rows i)

def checkRegion (r : RegionWitness) : Bool :=
  checkBranch r.normal r.divider r.positive &&
    checkBranch r.normal (r.divider.scale (-1)) r.negative

theorem dot_scale (a b : Vec) (k : ℤ) : (a.scale k).dot b = k * a.dot b := by
  simp [Vec.scale, Vec.dot]
  ring

theorem dot_sub (a b v : Vec) : (a.sub b).dot v = a.dot v - b.dot v := by
  simp [Vec.sub, Vec.dot]
  ring

theorem comparison_nonneg (normal divider v : Vec) (other : Option Nat) (row : Vec)
    (eq : comparisonRow normal divider other = some row)
    (maximal : ∀ r ∈ regions, r.normal.dot v ≤ normal.dot v)
    (sign : 0 ≤ divider.dot v) : 0 ≤ row.dot v := by
  cases other with
  | none =>
    simp [comparisonRow] at eq
    simpa [← eq] using sign
  | some i =>
    cases h : regions[i]? with
    | none => simp [comparisonRow, h] at eq
    | some region =>
      have member : region ∈ regions := List.mem_of_getElem? h
      have bound := maximal region member
      simp [comparisonRow, h] at eq
      rw [← eq, dot_sub]
      omega

theorem checkRow_sound (normal divider dual v : Vec) (r : RowWitness)
    (checked : checkRow normal divider dual r = true)
    (maximal : ∀ region ∈ regions, region.normal.dot v ≤ normal.dot v)
    (sign : 0 ≤ divider.dot v) : 0 ≤ dual.dot v := by
  cases h : comparisonRow normal divider r.other with
  | none => simp [checkRow, h] at checked
  | some row =>
    have nonneg := comparison_nonneg normal divider v r.other row h maximal sign
    simp only [checkRow, h, decide_eq_true_eq] at checked
    obtain ⟨dualPos, rowPos, eq⟩ := checked
    have evaluates := congrArg (fun w : Vec => w.dot v) eq
    simp only [dot_scale] at evaluates
    exact nonneg_of_mul_nonneg_right
      (show 0 ≤ r.dualFactor * dual.dot v by rw [evaluates]; exact mul_nonneg rowPos.le nonneg) dualPos

theorem checkBranch_sound (normal divider v : Vec) (b : BranchWitness)
    (checked : checkBranch normal divider b = true)
    (maximal : ∀ region ∈ regions, region.normal.dot v ≤ normal.dot v)
    (sign : 0 ≤ divider.dot v) :
    ∃ c ∈ cones, ∀ i, 0 ≤ (c.dual i).dot v := by
  cases h : cones[b.coneIndex]? with
  | none => simp [checkBranch, h] at checked
  | some c =>
    refine ⟨c, List.mem_of_getElem? h, fun i => ?_⟩
    simp only [checkBranch, h, List.all_eq_true] at checked
    exact checkRow_sound normal divider (c.dual i) v (b.rows i)
      (checked i (List.mem_finRange i)) maximal sign

private theorem list_maximizer {α : Type*} (f : α → ℤ) (items : List α)
    (nonempty : items ≠ []) : ∃ a ∈ items, ∀ b ∈ items, f b ≤ f a := by
  induction items with
  | nil => contradiction
  | cons a rest ih =>
    by_cases e : rest = []
    · subst rest
      simp
    · obtain ⟨best, member, bound⟩ := ih e
      by_cases h : f a ≤ f best
      · exact ⟨best, List.mem_cons_of_mem _ member, fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact h
          · exact bound b hb⟩
      · exact ⟨a, List.mem_cons_self, fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact le_rfl
          · exact (bound b hb).trans (le_of_not_ge h)⟩

theorem coverage_of_checked (checked : regions.all checkRegion = true) (v : Vec) :
    ∃ c ∈ cones, ∀ i, 0 ≤ (c.dual i).dot v := by
  obtain ⟨r, mem, maximal⟩ := list_maximizer (fun r => r.normal.dot v) regions (by simp [regions])
  have passes := List.all_eq_true.mp checked r mem
  have both : checkBranch r.normal r.divider r.positive = true ∧
      checkBranch r.normal (r.divider.scale (-1)) r.negative = true := by
    simpa [checkRegion] using passes
  by_cases h : 0 ≤ r.divider.dot v
  · exact checkBranch_sound _ _ v _ both.1 maximal h
  · apply checkBranch_sound _ _ v _ both.2 maximal
    rw [dot_scale]
    omega

set_option maxHeartbeats 0 in
theorem coverage_checked : regions.all checkRegion = true := by
  decide +kernel

theorem cone_coverage (v : Vec) : ∃ c ∈ cones, ∃ x : Fin 3 → ℤ,
    c.point x = v ∧ ∀ i, 0 ≤ x i := by
  obtain ⟨c, member, nonneg⟩ := coverage_of_checked coverage_checked v
  have valid := List.all_eq_true.mp cone_data_valid c member
  have det : c.determinant = 1 ∨ c.determinant = -1 := by
    simpa using (Bool.and_eq_true_iff.mp valid).1
  exact ⟨c, member, _, point_of_dual c det v, nonneg⟩

#print axioms cone_coverage

end A299898
