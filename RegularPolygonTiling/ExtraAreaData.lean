module

public import RegularPolygonTiling.Certificate

@[expose] public section
namespace RegularPolygonTiling

/-- The additional keys when the finite search allows every corner multiplicity. -/
def extraAreaKeys : List Key := [
  ⟨9, 1, 3, 5, 9⟩,
  ⟨10, 2, 7, 11, 20⟩,
  ⟨10, 3, 7, 20, 30⟩,
  ⟨12, 1, 3, 8, 12⟩,
  ⟨18, 3, 4, 11, 18⟩,
  ⟨21, 1, 9, 11, 21⟩,
  ⟨24, 1, 7, 16, 24⟩
]

/-- Additional exceptions to the signed-area and incidence tests at order sixty. -/
def largeAreaKeys : List Key := [⟨60, 1, 19, 40, 60⟩, ⟨60, 11, 20, 29, 60⟩]

end RegularPolygonTiling
