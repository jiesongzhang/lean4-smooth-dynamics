"""Verify the flag application in a Lean environment with mathlib.

Pass --flags-only to omit the separate Pesin extension and CenterJoint.
Add --smooth PATH for the tangent comparison. PATH names the pinned
smoothDynamics dependency of the newer Ledrappier-Young checkout.
With --smooth and no --flags-only, also check the smooth volume,
center graph and measurable graph applications against PesinBridge.
In this mode --core-only selects the first integration checkpoint.
The default includes the torus and projective models, the graph examples,
and the joint declaration audit.

The two arguments name checkouts of lean4-ledrappier-young and
lean4-ergodic-theory. Only the files listed in sources.txt are read from
them in the original check. The smooth check additionally reads smooth-sources.txt.
All intermediate files are confined to a temporary directory.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
from itertools import chain
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
ROOTS = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
JOBS = max(1, int(os.environ.get("JOBS", "3")))
FLAG_MODULES = [
    "TheoremBBridge.Comparison", "TheoremBBridge.Mass", "TheoremBBridge.Uniform",
    "TheoremBBridge.ConditionalBalls", "TheoremBBridge.FactorDimension",
    "TheoremBBridge.FactorComparison", "TheoremB", "CenterEntropy",
    "CenterFromFlag", "TheoremBBridge.BlockProduct", "TheoremBBridge.WordRate",
    "TheoremBBridge.Rectangles", "TheoremBBridge.FastProjection",
    "TheoremBBridge.LocalTrace", "TheoremBBridge.DiagonalDimension",
    "TheoremBBridge.ShiftDimension", "TheoremBRectangles", "CenterRectangles",
    "TheoremBBridge.BowenGeometry", "TheoremBBridge.BowenDimension", "TheoremBBridge.BowenUniform",
    "TheoremBBridge.BowenPlaques",
    "TheoremBBridge.CountingTransfer", "TheoremBBridge.CountingIncidence", "TheoremBBridge.CountingProduct", "TheoremBBridge.CountingDimension",
    "TheoremBBridge.CrossWord",
    "TheoremBBridge.BowenCoordinates",
    "TheoremBBridge.BowenFactor",
    "TheoremBBridge.BowenGap",
    "TheoremBBridge.BowenJoining",
    "TheoremBBridge.BowenJointRate",
    "TheoremBBridge.BowenPowers",
    "TheoremBBridge.BowenProduct",
    "TheoremBBridge.BowenPullback",
    "TheoremBBridge.BowenShift",
    "TheoremBBridge.BowenWeighted",
]


SMOOTH_MODULES = [
    "CenterSmooth",
    "TheoremBBase",
    "TheoremBBridge.Alignment",
    "TheoremBBridge.AmbientBoth",
    "TheoremBBridge.AmbientBound",
    "TheoremBBridge.AmbientChart",
    "TheoremBBridge.AmbientCombine",
    "TheoremBBridge.AmbientComparison",
    "TheoremBBridge.AmbientCone",
    "TheoremBBridge.AmbientCost",
    "TheoremBBridge.AmbientGain",
    "TheoremBBridge.AmbientGeometry",
    "TheoremBBridge.AmbientGrowth",
    "TheoremBBridge.AmbientHausdorff",
    "TheoremBBridge.AmbientJoint",
    "TheoremBBridge.AmbientLocal",
    "TheoremBBridge.AmbientLower",
    "TheoremBBridge.AmbientManifold",
    "TheoremBBridge.AmbientMass",
    "TheoremBBridge.AmbientOverlap",
    "TheoremBBridge.AmbientPadded",
    "TheoremBBridge.AmbientPast",
    "TheoremBBridge.AmbientPatch",
    "TheoremBBridge.AmbientPlaque",
    "TheoremBBridge.AmbientPointwise",
    "TheoremBBridge.AmbientRank",
    "TheoremBBridge.AmbientRefinement",
    "TheoremBBridge.AmbientRelative",
    "TheoremBBridge.AmbientRelativeBase",
    "TheoremBBridge.AmbientRelativeChord",
    "TheoremBBridge.AmbientRelativeCompare",
    "TheoremBBridge.AmbientRelativeEnvelope",
    "TheoremBBridge.AmbientRelativeFrame",
    "TheoremBBridge.AmbientRelativeFrequent",
    "TheoremBBridge.AmbientRelativeGeometry",
    "TheoremBBridge.AmbientRelativeMass",
    "TheoremBBridge.AmbientRelativePatch",
    "TheoremBBridge.AmbientRelativeTest",
    "TheoremBBridge.AmbientRelativeTransfer",
    "TheoremBBridge.AmbientRelativeUpper",
    "TheoremBBridge.AmbientRelativeVolume",
    "TheoremBBridge.AmbientSeen",
    "TheoremBBridge.AmbientTerminal",
    "TheoremBBridge.AmbientTests",
    "TheoremBBridge.AmbientTriple",
    "TheoremBBridge.AmbientTripleBall",
    "TheoremBBridge.AmbientUpper",
    "TheoremBBridge.AmbientVolume",
    "TheoremBBridge.AmbientWindow",
    "TheoremBBridge.BallComparison",
    "TheoremBBridge.BallDilation",
    "TheoremBBridge.BaseSeen",
    "TheoremBBridge.CenterRates",
    "TheoremBBridge.CountingDirection",
    "TheoremBBridge.CountingExact",
    "TheoremBBridge.CountingMarker",
    "TheoremBBridge.CountingObservation",
    "TheoremBBridge.CountingReset",
    "TheoremBBridge.CountingTransverse",
    "TheoremBBridge.CountingVisit",
    "TheoremBBridge.CountingWindow",
    "TheoremBBridge.ErgodicDimension",
    "TheoremBBridge.FactorBall",
    "TheoremBBridge.FactorLocal",
    "TheoremBBridge.FactorSeen",
    "TheoremBBridge.FactorUpper",
    "TheoremBBridge.FastEntropy",
    "TheoremBBridge.FastGraph",
    "TheoremBBridge.GainIntrinsic",
    "TheoremBBridge.GapControl",
    "TheoremBBridge.LeafSpectrum",
    "TheoremBBridge.NeutralBlock",
    "TheoremBBridge.NeutralControl",
    "TheoremBBridge.NeutralCuts",
    "TheoremBBridge.NeutralDelay",
    "TheoremBBridge.NeutralDisks",
    "TheoremBBridge.NeutralEntropy",
    "TheoremBBridge.NeutralFlag",
    "TheoremBBridge.NeutralFormula",
    "TheoremBBridge.NeutralMarker",
    "TheoremBBridge.ProjectedProfile",
    "TheoremBBridge.ProjectionCost",
    "TheoremBBridge.ProjectionLikelihood",
    "TheoremBBridge.RelativeLocalCover",
    "TheoremBBridge.RelativeLocalInterpolate",
    "TheoremBBridge.RelativeLocalLower",
    "TheoremBBridge.RelativeLocalMass",
    "TheoremBBridge.RelativeLocalOverlap",
    "TheoremBBridge.RelativeLocalRadii",
    "TheoremBBridge.RelativeLocalSpread",
    "TheoremBBridge.RelativeLocalUpper",
    "TheoremBBridge.RelativeSlope",
    "TheoremBBridge.RelativeTransfer",
    "TheoremBBridge.SpectralFactor",
    "TheoremBBridge.SpectralProfile",
    "TheoremBBridge.Spectrum",
    "TheoremBBridge.SpectrumCenter",
    "TheoremBBridge.SpectrumCore",
    "TheoremBBridge.SpectrumExcess",
    "TheoremBBridge.SpectrumExcessAlgebra",
    "TheoremBBridge.SpectrumExcessBand",
    "TheoremBBridge.SpectrumExcessMeasure",
    "TheoremBBridge.SpectrumExcessMidpoint",
    "TheoremBBridge.SpectrumExcessOrbit",
    "TheoremBBridge.SpectrumExcessRank",
    "TheoremBBridge.SpectrumExcessSplit",
    "TheoremBBridge.SpectrumExcessTangent",
    "TheoremBBridge.SpectrumMetric",
    "TheoremBBridge.SpectrumRank",
    "TheoremBBridge.SumCases",
    "TheoremBBridge.TangentDirection",
    "TheoremBBridge.TerminalLaw",
    "TheoremBBridge.VerticalZero",
    "TheoremBExact",
    "TheoremBGeneral",
    "TheoremBNeutral",
    "TheoremBPointwise",
    "TheoremBRelative",
    "TheoremBSmooth",
    "TheoremBSum",
]


INTEGRATION_MODULES = [
    "CenterIntrinsic",
    "CenterOrbits",
    "CenterVolume",
    "ConditionalInvariance",
    "ConditionalTransport",
    "MeasurableSection",
    "TheoremBBridge.ArcContinue",
    "TheoremBBridge.ArcGerm",
    "TheoremBBridge.ArcStrong",
    "TheoremBBridge.EntropyCut",
    "TheoremBBridge.EqualCut",
    "TheoremBBridge.FlatDescent",
    "TheoremBBridge.FlatLifts",
    "TheoremBBridge.FlatQuotient",
    "TheoremBBridge.GeneralLiftCut",
    "TheoremBBridge.GeneralLiftDisks",
    "TheoremBBridge.GeneralLiftEntire",
    "TheoremBBridge.GeneralLiftEntropy",
    "TheoremBBridge.GeneralLiftIntrinsic",
    "TheoremBBridge.GeneralLiftLabel",
    "TheoremBBridge.GeneralLiftProjection",
    "TheoremBBridge.GeneralLiftSubordinate",
    "TheoremBBridge.GraphConditional",
    "TheoremBBridge.GraphLabels",
    "TheoremBBridge.LiftTransport",
    "TheoremBBridge.MeasurableLift",
    "TheoremBBridge.SlopeAngle",
    "TheoremBBridge.SlopeArc",
    "TheoremBBridge.SlopeArcSpeed",
    "TheoremBBridge.SlopeArcs",
    "TheoremBBridge.SlopeAssembly",
    "TheoremBBridge.SlopeAt",
    "TheoremBBridge.SlopeBand",
    "TheoremBBridge.SlopeCanonical",
    "TheoremBBridge.SlopeChart",
    "TheoremBBridge.SlopeComparisons",
    "TheoremBBridge.SlopeCondition",
    "TheoremBBridge.SlopeConstruct",
    "TheoremBBridge.SlopeCoverage",
    "TheoremBBridge.SlopeDerivative",
    "TheoremBBridge.SlopeDirection",
    "TheoremBBridge.SlopeDisk",
    "TheoremBBridge.SlopeDistortion",
    "TheoremBBridge.SlopeFastGap",
    "TheoremBBridge.SlopeFastLog",
    "TheoremBBridge.SlopeFrame",
    "TheoremBBridge.SlopeGeometry",
    "TheoremBBridge.SlopeIndependence",
    "TheoremBBridge.SlopeIntrinsic",
    "TheoremBBridge.SlopeInverse",
    "TheoremBBridge.SlopeLines",
    "TheoremBBridge.SlopeLocal",
    "TheoremBBridge.SlopeMotion",
    "TheoremBBridge.SlopeObservation",
    "TheoremBBridge.SlopeOscillation",
    "TheoremBBridge.SlopeParameter",
    "TheoremBBridge.SlopePast",
    "TheoremBBridge.SlopeProducts",
    "TheoremBBridge.SlopeRadial",
    "TheoremBBridge.SlopeRates",
    "TheoremBBridge.SlopeScale",
    "TheoremBBridge.SlopeTracking",
    "TheoremBBridge.SlopeTube",
    "TheoremBBridge.SlopeUnitMap",
    "TheoremBBridge.SlopeUnitSpeed",
    "TheoremBBridge.SlopeWindow",
    "TheoremBBridge.SlopeWindowAssign",
    "TheoremBBridge.SlopeWindowBasis",
    "TheoremBBridge.SlopeWindowBounds",
    "TheoremBBridge.SlopeWindowCone",
    "TheoremBBridge.SlopeWindowCreate",
    "TheoremBBridge.SlopeWindowFixed",
    "TheoremBBridge.SlopeWindowFrame",
    "TheoremBBridge.SlopeWindowHeight",
    "TheoremBBridge.SlopeWindowLocate",
    "TheoremBBridge.SlopeWindowNormalize",
    "TheoremBBridge.SlopeWindowOrder",
    "TheoremBBridge.SlopeWindowRates",
    "TheoremBBridge.SlopeWindowResidual",
    "TheoremBBridge.SlopeWindowUnique",
    "TheoremBBridge.SlopeWindowUpdate",
    "TheoremBBridge.SlopeWindowWinner",
    "TheoremBBridge.SpectrumVolumeCenter",
    "TheoremBBridge.SpectrumVolumeChart",
    "TheoremBBridge.SpectrumVolumeDCenter",
    "TheoremBBridge.SpectrumVolumeEntropy",
    "TheoremBBridge.SpectrumVolumeFubini",
    "TheoremBBridge.SpectrumVolumeLine",
    "TheoremBBridge.SpectrumVolumeLines",
    "TheoremBBridge.SpectrumVolumeMass",
    "TheoremBBridge.SpectrumVolumeOrbit",
    "TheoremBBridge.SpectrumVolumePure",
    "TheoremBBridge.SpectrumVolumeRank",
    "TheoremBBridge.VerticalAction",
    "TheoremBBridge.VerticalAffine",
    "TheoremBBridge.VerticalArc",
    "TheoremBBridge.VerticalArcCone",
    "TheoremBBridge.VerticalAtlas",
    "TheoremBBridge.VerticalBundle",
    "TheoremBBridge.VerticalCenter",
    "TheoremBBridge.VerticalCenterCurves",
    "TheoremBBridge.VerticalChord",
    "TheoremBBridge.VerticalCoefficient",
    "TheoremBBridge.VerticalCone",
    "TheoremBBridge.VerticalConnected",
    "TheoremBBridge.VerticalCoordinates",
    "TheoremBBridge.VerticalCurves",
    "TheoremBBridge.VerticalDensity",
    "TheoremBBridge.VerticalDerivative",
    "TheoremBBridge.VerticalDirectional",
    "TheoremBBridge.VerticalDisk",
    "TheoremBBridge.VerticalFamily",
    "TheoremBBridge.VerticalFlat",
    "TheoremBBridge.VerticalFlow",
    "TheoremBBridge.VerticalGeometry",
    "TheoremBBridge.VerticalGerm",
    "TheoremBBridge.VerticalGerms",
    "TheoremBBridge.VerticalGraph",
    "TheoremBBridge.VerticalGraphTrace",
    "TheoremBBridge.VerticalGraphs",
    "TheoremBBridge.VerticalHolder",
    "TheoremBBridge.VerticalHolderLift",
    "TheoremBBridge.VerticalImmersion",
    "TheoremBBridge.VerticalInverse",
    "TheoremBBridge.VerticalJet",
    "TheoremBBridge.VerticalKernel",
    "TheoremBBridge.VerticalLift",
    "TheoremBBridge.VerticalLiftedArc",
    "TheoremBBridge.VerticalLocal",
    "TheoremBBridge.VerticalMap",
    "TheoremBBridge.VerticalModel",
    "TheoremBBridge.VerticalNatural",
    "TheoremBBridge.VerticalNear",
    "TheoremBBridge.VerticalOrient",
    "TheoremBBridge.VerticalOscillation",
    "TheoremBBridge.VerticalPast",
    "TheoremBBridge.VerticalPatch",
    "TheoremBBridge.VerticalPesin",
    "TheoremBBridge.VerticalPlanar",
    "TheoremBBridge.VerticalPlane",
    "TheoremBBridge.VerticalProjection",
    "TheoremBBridge.VerticalProjective",
    "TheoremBBridge.VerticalPropagation",
    "TheoremBBridge.VerticalQuotient",
    "TheoremBBridge.VerticalRates",
    "TheoremBBridge.VerticalRegular",
    "TheoremBBridge.VerticalReparam",
    "TheoremBBridge.VerticalReturn",
    "TheoremBBridge.VerticalSheet",
    "TheoremBBridge.VerticalSheets",
    "TheoremBBridge.VerticalSmooth",
    "TheoremBBridge.VerticalStrict",
    "TheoremBBridge.VerticalStrong",
    "TheoremBBridge.VerticalSupported",
    "TheoremBBridge.VerticalTangent",
    "TheoremBBridge.VerticalTheoremD",
    "TheoremBBridge.VerticalTrace",
    "TheoremBBridge.VerticalTransform",
    "TheoremBBridge.VerticalTube",
    "TheoremBBridge.VerticalTypical",
    "TheoremBBridge.VerticalVelocity",
    "TheoremBBridge.VerticalVolume",
    "TheoremBBridge.VerticalWindow",
    "TheoremDAutomatic",
    "TheoremDCone",
    "TheoremDEndpoint",
    "TheoremDFlat",
    "TheoremDIntegral",
    "TheoremDIntrinsic",
    "TheoremDLines",
    "TheoremDNegative",
    "TheoremDPatches",
    "TheoremDRegularity",
    "TheoremDTorus",
    "TheoremDWindow",
]


SUPPLEMENT_MODULES = [
    "TheoremBBridge.ArcAngle",
    "TheoremBBridge.ArcLog",
    "TheoremBBridge.ArcOscCompare",
    "TheoremBBridge.ArcPair",
    "TheoremBBridge.ArcQuotient",
    "TheoremBBridge.ArcReverse",
    "TheoremBBridge.ArcWindow",
    "TheoremBBridge.LiftedStrongArc",
    "TheoremBBridge.SlopeUnstableArc",
    "TheoremBBridge.SlopeUnstableBack",
    "TheoremBBridge.SlopeUnstableData",
    "TheoremBBridge.SlopeUnstableField",
    "TheoremBBridge.SlopeUnstableFixed",
    "TheoremBBridge.SlopeUnstableGraph",
    "TheoremBBridge.SlopeUnstableLength",
    "TheoremBBridge.SlopeUnstableLift",
    "TheoremBBridge.SlopeUnstableLimit",
    "TheoremBBridge.SlopeUnstableModel",
    "TheoremBBridge.SlopeUnstableOrbit",
    "TheoremBBridge.SlopeUnstableSmooth",
    "TheoremBBridge.SlopeUnstableTangent",
    "TheoremBBridge.SlopeUnstableTangentLine",
    "TheoremBBridge.SlopeUnstableTorus",
    "TheoremBBridge.VerticalBaseSurface",
    "TheoremBBridge.VerticalSurfaces",
    "TheoremBBridge.VerticalTangency",
    "TheoremDAngle",
    "TheoremDPerturbation",
]


GEOMETRY_MODULES = [
    "TheoremBBridge.ApproxDensity",
    "TheoremBBridge.ApproxFlat",
    "TheoremBBridge.ApproxHausdorff",
    "TheoremBBridge.ApproxPieces",
    "TheoremBBridge.ApproxVolume",
    "TheoremBBridge.ArcUnitCompare",
    "TheoremBBridge.ArcUnitField",
    "TheoremBBridge.ArcUnitGeometry",
    "TheoremBBridge.ArcUnitLimits",
    "TheoremBBridge.ArcUnitSigns",
    "TheoremBBridge.CJAlong",
    "TheoremBBridge.CJColumns",
    "TheoremBBridge.CJContinuous",
    "TheoremBBridge.CJCover",
    "TheoremBBridge.CJDescent",
    "TheoremBBridge.CJField",
    "TheoremBBridge.CJFrame",
    "TheoremBBridge.CJLimit",
    "TheoremBBridge.CJManifold",
    "TheoremBBridge.CJMetric",
    "TheoremBBridge.CJMetricCone",
    "TheoremBBridge.CJMetricLocal",
    "TheoremBBridge.CJSmooth",
    "TheoremBBridge.CJTransform",
    "TheoremBBridge.CLAxis",
    "TheoremBBridge.CLCenter",
    "TheoremBBridge.CLCircle",
    "TheoremBBridge.CLCompact",
    "TheoremBBridge.CLDescent",
    "TheoremBBridge.CLFixed",
    "TheoremBBridge.CLFlat",
    "TheoremBBridge.CLFlow",
    "TheoremBBridge.CLFoliation",
    "TheoremBBridge.CLGraph",
    "TheoremBBridge.CLIntegral",
    "TheoremBBridge.CLJoint",
    "TheoremBBridge.CLLimit",
    "TheoremBBridge.CLMatching",
    "TheoremBBridge.CLOrbit",
    "TheoremBBridge.CLPeriod",
    "TheoremBBridge.CLQuotient",
    "TheoremBBridge.CLSecant",
    "TheoremBBridge.CLShadowWindow",
    "TheoremBBridge.CLTangent",
    "TheoremBBridge.CLTolerance",
    "TheoremBBridge.CUAutomorphism",
    "TheoremBBridge.CUBlockSpectrum",
    "TheoremBBridge.CUCanonical",
    "TheoremBBridge.CUCrossing",
    "TheoremBBridge.CUEigen",
    "TheoremBBridge.CUField",
    "TheoremBBridge.CUFinal",
    "TheoremBBridge.CUFinalAngle",
    "TheoremBBridge.CUFinalHolder",
    "TheoremBBridge.CUFinalPower",
    "TheoremBBridge.CUFixed",
    "TheoremBBridge.CUFlags",
    "TheoremBBridge.CUFoliation",
    "TheoremBBridge.CUGraph",
    "TheoremBBridge.CUHyperbolic",
    "TheoremBBridge.CUIntersection",
    "TheoremBBridge.CULattice",
    "TheoremBBridge.CULimit",
    "TheoremBBridge.CUOrbit",
    "TheoremBBridge.CUPlane",
    "TheoremBBridge.CUProduct",
    "TheoremBBridge.CUTorusAtlas",
    "TheoremBBridge.CUTorusDescent",
    "TheoremBBridge.CUTorusFrame",
    "TheoremBBridge.CUTorusHaar",
    "TheoremBBridge.CUTorusHausdorff",
    "TheoremBBridge.CUTorusLipschitz",
    "TheoremBBridge.CUTorusMetric",
    "TheoremBBridge.CUTorusModel",
    "TheoremBBridge.CUTorusSmooth",
    "TheoremBBridge.CUTorusSplit",
    "TheoremBBridge.CUTorusVolume",
    "TheoremBBridge.GraphBound",
    "TheoremBBridge.GraphBoundLocal",
    "TheoremBBridge.LocalBox",
    "TheoremBBridge.LocalBoxPacking",
    "TheoremBBridge.LocalDensity",
    "TheoremBBridge.RealProjectiveChart",
    "TheoremBBridge.RealProjectiveMap",
    "TheoremBBridge.RealProjectiveMetric",
    "TheoremBBridge.RealProjectiveModel",
    "TheoremBBridge.RealProjectivePack",
    "TheoremBBridge.RealProjectivePlane",
    "TheoremBBridge.RealProjectiveSmooth",
    "TheoremBBridge.RealProjectiveTotal",
    "TheoremBBridge.RegularityTorus",
    "TheoremBBridge.SurfaceConstruction",
    "TheoremBBridge.SurfaceFrame",
    "TheoremBBridge.SurfaceJets",
    "TheoremBBridge.SurfaceOrbit",
    "TheoremBBridge.SurfacePair",
    "TheoremBBridge.SurfaceStrong",
    "TheoremBBridge.SurfaceWindow",
    "TheoremBBridge.TorusWindow",
    "TheoremDArcLength",
    "TheoremDCenterGraphs",
    "TheoremDFlatModel",
    "TheoremDLocal",
    "TheoremDProduct",
]

EXAMPLE_MODULES = [
    "TheoremBBridge.ExampleAction",
    "TheoremBBridge.ExampleAmbient",
    "TheoremBBridge.ExampleArea",
    "TheoremBBridge.ExampleBaseLeaf",
    "TheoremBBridge.ExampleBoundary",
    "TheoremBBridge.ExampleChartTail",
    "TheoremBBridge.ExampleCircle",
    "TheoremBBridge.ExampleConditionalRate",
    "TheoremBBridge.ExampleCylinders",
    "TheoremBBridge.ExampleDrop",
    "TheoremBBridge.ExampleDropPower",
    "TheoremBBridge.ExampleEntropyCut",
    "TheoremBBridge.ExampleExact",
    "TheoremBBridge.ExampleExactLimit",
    "TheoremBBridge.ExampleFast",
    "TheoremBBridge.ExampleFiber",
    "TheoremBBridge.ExampleFrostman",
    "TheoremBBridge.ExampleGain",
    "TheoremBBridge.ExampleGap",
    "TheoremBBridge.ExampleGlobal",
    "TheoremBBridge.ExampleHaar",
    "TheoremBBridge.ExampleHaarAverage",
    "TheoremBBridge.ExampleHaarCode",
    "TheoremBBridge.ExampleHaarDefect",
    "TheoremBBridge.ExampleHaarDifference",
    "TheoremBBridge.ExampleHaarEntropy",
    "TheoremBBridge.ExampleHaarGraphs",
    "TheoremBBridge.ExampleHaarLaw",
    "TheoremBBridge.ExampleHaarLeaf",
    "TheoremBBridge.ExampleHaarLift",
    "TheoremBBridge.ExampleHaarLoss",
    "TheoremBBridge.ExampleHaarPair",
    "TheoremBBridge.ExampleHaarPartition",
    "TheoremBBridge.ExampleHaarSlice",
    "TheoremBBridge.ExampleHaarSupport",
    "TheoremBBridge.ExampleHaarTracking",
    "TheoremBBridge.ExampleHaarTube",
    "TheoremBBridge.ExampleHolder",
    "TheoremBBridge.ExampleHolderBox",
    "TheoremBBridge.ExampleHolderDimension",
    "TheoremBBridge.ExampleHolderSharp",
    "TheoremBBridge.ExampleHolderStrip",
    "TheoremBBridge.ExampleHoles",
    "TheoremBBridge.ExampleJointRadius",
    "TheoremBBridge.ExampleJointSeries",
    "TheoremBBridge.ExampleLaw",
    "TheoremBBridge.ExampleLift",
    "TheoremBBridge.ExampleLineBlocks",
    "TheoremBBridge.ExampleLoss",
    "TheoremBBridge.ExampleMass",
    "TheoremBBridge.ExampleMetric",
    "TheoremBBridge.ExampleOffset",
    "TheoremBBridge.ExamplePatch",
    "TheoremBBridge.ExamplePlane",
    "TheoremBBridge.ExampleRate",
    "TheoremBBridge.ExampleRatioLaw",
    "TheoremBBridge.ExampleRatioLawMass",
    "TheoremBBridge.ExampleSeries",
    "TheoremBBridge.ExampleSharpEntropy",
    "TheoremBBridge.ExampleStableArea",
    "TheoremBBridge.ExampleStableLine",
    "TheoremBBridge.ExampleStableProduct",
    "TheoremBBridge.ExampleStableTransfer",
    "TheoremBBridge.ExampleUpperHausdorff",
    "TheoremBBridge.ExampleVerticalBound",
    "TheoremBBridge.ExampleWindowCut",
]

FAMILY_MODULES = [
    "FourierDensity",
    "FourierSeparation",
    "TheoremBBridge.FamilyConcentration",
    "TheoremBBridge.FamilyUniform",
    "FourierExamples",
    "TheoremBBridge.FamilyBaseLeaf",
    "TheoremBBridge.FamilyBaseLift",
    "TheoremBBridge.FamilyBijection",
    "TheoremBBridge.FamilyBox",
    "TheoremBBridge.FamilyBoxLower",
    "TheoremBBridge.FamilyData",
    "TheoremBBridge.FamilyDense",
    "TheoremBBridge.FamilyFast",
    "TheoremBBridge.FamilyFiberMetric",
    "TheoremBBridge.FamilyFiberRates",
    "TheoremBBridge.FamilyFlags",
    "TheoremBBridge.FamilyHaar",
    "TheoremBBridge.FamilyHolder",
    "TheoremBBridge.FamilyHolderGrowth",
    "TheoremBBridge.FamilyHolderLinear",
    "TheoremBBridge.FamilyHolderSharp",
    "TheoremBBridge.FamilyMeasure",
    "TheoremBBridge.FamilyOffsets",
    "TheoremBBridge.FamilyPower",
    "TheoremBBridge.FamilySeries",
    "TheoremBBridge.FamilySeriesLift",
    "TheoremBBridge.FamilySystem",
    "TheoremBBridge.FamilyTorus",
    "TheoremBBridge.FamilyUnique",
]


def module_path(name, ext):
    return Path(*name.split(".")).with_suffix(ext)


def verify(ly, et, work, flags_only, smooth=None, core_only=False):
    modules = list(FLAG_MODULES)
    if not flags_only:
        modules.append("CenterJoint")
    if smooth:
        modules.extend(SMOOTH_MODULES)
        if not flags_only:
            modules.extend(INTEGRATION_MODULES)
            if not core_only:
                modules.extend(SUPPLEMENT_MODULES)
                modules.extend(GEOMETRY_MODULES)
                modules.extend(EXAMPLE_MODULES)
                modules.extend(FAMILY_MODULES)
    src = work / "src"
    obj = work / "obj"
    src.mkdir()
    obj.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [obj, *ROOTS])),
               LEAN_NUM_THREADS=os.environ.get("MODULE_THREADS", "2"))
    external = {}
    lines = (HERE / "sources.txt").read_text().splitlines()
    if smooth:
        lines.extend((HERE / "smooth-sources.txt").read_text().splitlines())
    for line in lines:
        digest, package, rel = line.split()
        data = {"ly": ly, "et": et, "sm": smooth}[package].joinpath(rel).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Unexpected contents of {package}/{rel}")
        external[Path(rel)] = data

    # Lean locates a package by its first path component. Both source trees
    # contribute modules to these packages, so present a single directory
    # per package, with links to the already built files.
    for package in ["InvariantGraphs", "ErgodicTheory", "SmoothDynamics",
                    "SmoothDynamicsErgodic"]:
        for root in ROOTS:
            # Lean resolves the package root and its children in the same
            # directory. Include the umbrella module (e.g. SmoothDynamics.olean).
            for p in chain(root.glob(package + ".*"), (root / package).rglob("*")):
                if p.is_file() and p.suffix in (".olean", ".private", ".server", ".ir"):
                    dest = obj / p.relative_to(root)
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    if not dest.exists():
                        dest.symlink_to(p)
    deps = {}

    def visit(name):
        if name in deps:
            return
        target = module_path(name, ".olean")
        if name not in modules and any((r / target).is_file() for r in ROOTS):
            return
        path = module_path(name, ".lean")
        if name in modules:
            data = (HERE / path).read_bytes()
        elif path in external:
            data = external[path]
        elif name.startswith("SmoothDynamics"):
            data = (REPO / path).read_bytes()
        else:
            raise FileNotFoundError(f"Missing built dependency {name}")
        out = src / path
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(data)
        imports = re.findall(r"^(?:public )?(?:meta )?import (?:all )?([.\w]+)",
                             data.decode(), re.M)
        deps[name] = set(imports)
        for imported in imports:
            visit(imported)

    for name in modules:
        visit(name)

    def build(name):
        output = obj / module_path(name, ".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        if output.is_symlink():
            raise RuntimeError(f"Conflicting object {output}")
        flags = ["-DwarningAsError=true"] if name in modules else []
        subprocess.run(["lean", *flags, "-o", output, module_path(name, ".lean")],
                       env=env, cwd=src, check=True)

    pending = {}
    print(f"Compiling {len(deps)} modules.", flush=True)
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        while deps:
            for name in sorted(deps):
                if name not in pending and deps[name].isdisjoint(deps):
                    pending[name] = pool.submit(build, name)
            if not pending:
                raise RuntimeError(f"Cyclic imports among {sorted(deps)}")
            done, _ = wait(pending.values(), return_when=FIRST_COMPLETED)
            for n in list(pending):
                if pending[n] in done:
                    pending.pop(n).result()
                    del deps[n]
                    print(f"Built {n}", flush=True)

    tests = ["test/Flags.lean"]
    if not flags_only:
        tests.append("test/Axioms.lean")
    if smooth:
        tests.append("test/Smooth.lean")
        if not flags_only:
            tests.append("test/Integration.lean")
            if not core_only:
                tests.extend(["test/Supplement.lean", "test/Models.lean", "test/All.lean"])
    for test in tests:
        subprocess.run(["lean", "-DwarningAsError=true", test],
                       env=env, cwd=HERE, check=True)

    def replay(n):
        subprocess.run(["leanchecker", "-v", n], cwd=src,
                       env=dict(env, LEAN_NUM_THREADS="1"), check=True)

    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        list(pool.map(replay, modules))
    print(f"PASS. Replayed {len(modules)} application modules.")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ly", type=Path)
    parser.add_argument("et", type=Path)
    parser.add_argument("--flags-only", action="store_true")
    parser.add_argument("--smooth", type=Path, metavar="SMOOTH_DEP")
    parser.add_argument("--core-only", action="store_true",
                        help="omit the supplement, concrete models, examples and joint audit")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="ly-graphs-") as tmp:
        verify(args.ly.resolve(), args.et.resolve(), Path(tmp), args.flags_only,
               args.smooth.resolve() if args.smooth else None, args.core_only)
