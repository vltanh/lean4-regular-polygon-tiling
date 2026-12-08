module

public meta import Lean.Elab.Command
import all Palomar.Solution
import all RegularPolygonTiling
import all RegularPolygonTiling.AngleSearch
import all RegularPolygonTiling.AngularPacking
import all RegularPolygonTiling.AreaSign
import all RegularPolygonTiling.AreaSignSearch
import all RegularPolygonTiling.BankPotentials
import all RegularPolygonTiling.BoundaryIntervals
import all RegularPolygonTiling.BoundedOrders
import all RegularPolygonTiling.CapFreeIncidence
import all RegularPolygonTiling.CapFreeSearch
import all RegularPolygonTiling.Catalogue
import all RegularPolygonTiling.Certificate
import all RegularPolygonTiling.Classification
import all RegularPolygonTiling.CleanFans
import all RegularPolygonTiling.CleanLabels
import all RegularPolygonTiling.ConjugateArea
import all RegularPolygonTiling.CornerCap
import all RegularPolygonTiling.CornerFans
import all RegularPolygonTiling.CornerLaws
import all RegularPolygonTiling.CornerResidues
import all RegularPolygonTiling.CornerWinding
import all RegularPolygonTiling.CutCoordinates
import all RegularPolygonTiling.CyclotomicArea
import all RegularPolygonTiling.Data
import all RegularPolygonTiling.DecagonEdge
import all RegularPolygonTiling.DecagonIncidence
import all RegularPolygonTiling.Defs
import all RegularPolygonTiling.EdgeDirections
import all RegularPolygonTiling.ExtraAreaData
import all RegularPolygonTiling.ExtraAreaObstructions
import all RegularPolygonTiling.FanGeometry
import all RegularPolygonTiling.FirstCornerConjugacy
import all RegularPolygonTiling.FirstPolygonSide
import all RegularPolygonTiling.FrozenAngles
import all RegularPolygonTiling.GeometricRoutes
import all RegularPolygonTiling.Geometry
import all RegularPolygonTiling.GridConjugation
import all RegularPolygonTiling.HalfCornerFamilies
import all RegularPolygonTiling.HalfCornerLaw
import all RegularPolygonTiling.HalfCornerTemplates
import all RegularPolygonTiling.IncidenceRank
import all RegularPolygonTiling.InternalCut
import all RegularPolygonTiling.IntervalUnit
import all RegularPolygonTiling.LineCurrents
import all RegularPolygonTiling.LineFrames
import all RegularPolygonTiling.LocalAngles
import all RegularPolygonTiling.LocalVertexWeights
import all RegularPolygonTiling.MarkedRays
import all RegularPolygonTiling.MismatchRouting
import all RegularPolygonTiling.Obstructions
import all RegularPolygonTiling.OneCornerLaw
import all RegularPolygonTiling.OppositeEdges
import all RegularPolygonTiling.OrderedCut
import all RegularPolygonTiling.OrientedRoutes
import all RegularPolygonTiling.PassingLine
import all RegularPolygonTiling.PassingTiles
import all RegularPolygonTiling.PolygonArea
import all RegularPolygonTiling.PolygonCornerAngle
import all RegularPolygonTiling.PolygonSideFans
import all RegularPolygonTiling.PublishedReduction
import all RegularPolygonTiling.RadialFans
import all RegularPolygonTiling.RationalIncidence
import all RegularPolygonTiling.RealDissection
import all RegularPolygonTiling.RegularDefects
import all RegularPolygonTiling.RegularMetric
import all RegularPolygonTiling.RegularSideRatio
import all RegularPolygonTiling.RegularVertexAngles
import all RegularPolygonTiling.ResidueDescent
import all RegularPolygonTiling.RoutingWords
import all RegularPolygonTiling.RunEndpoint
import all RegularPolygonTiling.SectorAngles
import all RegularPolygonTiling.SectorFan
import all RegularPolygonTiling.SourceGeometry
import all RegularPolygonTiling.StarCorner
import all RegularPolygonTiling.SupportingEdges
import all RegularPolygonTiling.ThirdsHalf
import all RegularPolygonTiling.TileAdjacency
import all RegularPolygonTiling.TileImages
import all RegularPolygonTiling.TilingArea
import all RegularPolygonTiling.TipExclusion
import all RegularPolygonTiling.TriangleCurrents
import all RegularPolygonTiling.TrigonometricArea
import all RegularPolygonTiling.UniformCornerCap
import all RegularPolygonTiling.VertexIncidence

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
