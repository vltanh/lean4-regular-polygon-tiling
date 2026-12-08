module

public import RegularPolygonTiling.Data

@[expose] public section

namespace RegularPolygonTiling

/-- Check the correspondence of the advertised rows with the rows audited by
the integral linear-combination certificates. -/
theorem systems_from_records :
    boundarySystems = records.map (fun r => (r.key, r.rows)) := by decide

theorem keys_from_records : exceptionalKeys = records.map Record.key := by
  rw [exceptionalKeys, systems_from_records, List.map_map]
  rfl

end RegularPolygonTiling
