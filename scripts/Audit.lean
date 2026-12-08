module

public meta import Lean.Elab.Command
import all Palomar.Solution
import all RegularPolygonTiling
import all RegularPolygonTiling.AngleSearch
import all RegularPolygonTiling.Catalogue
import all RegularPolygonTiling.Certificate
import all RegularPolygonTiling.Classification
import all RegularPolygonTiling.CyclotomicArea
import all RegularPolygonTiling.Data
import all RegularPolygonTiling.DecagonEdge
import all RegularPolygonTiling.Defs
import all RegularPolygonTiling.FanGeometry
import all RegularPolygonTiling.FirstPolygonSide
import all RegularPolygonTiling.Geometry
import all RegularPolygonTiling.Obstructions
import all RegularPolygonTiling.PolygonArea
import all RegularPolygonTiling.SectorAngles
import all RegularPolygonTiling.SectorFan
import all RegularPolygonTiling.SupportingEdges
import all RegularPolygonTiling.TilingArea
import all RegularPolygonTiling.TrigonometricArea

/-! Check the axioms of every declaration in the library and Solution, including private
declarations. Each module is imported with `import all` to expose its proof bodies. -/

open Lean Elab Command

elab "#audit" : command => do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut failures : Array String := #[]
  for moduleName in env.header.moduleNames, moduleData in env.header.moduleData do
    if (`RegularPolygonTiling).isPrefixOf moduleName || moduleName == `Palomar.Solution then
      for decl in moduleData.constNames do
        let axioms ← liftCoreM <| collectAxioms decl
        let unexpected := axioms.filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          failures := failures.push s!"{decl}: {unexpected.toList}"
  unless failures.isEmpty do
    throwError ("Unexpected axioms:\n" ++ "\n".intercalate failures.toList)
  logInfo "The library and Solution use only Lean's standard axioms."

#audit
