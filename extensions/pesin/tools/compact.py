"""Make a local, lower-memory copy of Castro's library for Lake.

Only import lines change. No declarations, options,
or proofs are edited. Run this in the project directory after fetching deps.
"""
from pathlib import Path
import hashlib, json, shutil
BASE = """import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
"""
POW = """import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
"""
ROOTS = {
 'Basic': """import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
""",
 'Pesin/Maldonado/Proofs/SRBDensityAux': """import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
""",

 'Manifold/RiemannianDistance': BASE,
 'Pesin/Defs/Regularity': BASE,
 'Pesin/Oseledets/Splitting': BASE,
 'Pesin/Unstable/ChartsHolder': BASE,
 'Pesin/Maldonado/Basic': BASE,
 'Pesin/Charts/PivotScale': POW,
 'Pesin/Charts/ExponentialApproximation': POW,
}
def compact(folder):
    # SRB only needs the kernel API from the Section2EM import tree.
    srb = folder / 'RenormalisationCLT/Pesin/Defs/SRB.lean'
    orig = srb.read_bytes().replace(b'\r\n', b'\n')
    old = b'import RenormalisationCLT.Section2EM\n'
    if orig.count(old) != 1:
        raise ValueError(f'Unexpected source header in {srb}')
    new = orig.replace(old, b'import Mathlib.Probability.Kernel.CompProdEqIff\n')
    srb.write_bytes(new)
    print('Pesin/Defs/SRB', hashlib.sha256(orig).hexdigest(), hashlib.sha256(new).hexdigest())
    # The compact import graph requires Portmanteau explicitly.
    hol = folder / 'RenormalisationCLT/Pesin/HolonomyLimit.lean'
    orig = hol.read_bytes().replace(b'\r\n', b'\n')
    new = b'import Mathlib.MeasureTheory.Measure.Portmanteau\n' + orig
    hol.write_bytes(new)
    print('Pesin/HolonomyLimit', hashlib.sha256(orig).hexdigest(), hashlib.sha256(new).hexdigest())
    unstable = folder / 'RenormalisationCLT/Pesin/Defs/Unstable.lean'
    original = unstable.read_bytes().replace(b'\r\n', b'\n')
    updated = b'import Mathlib.MeasureTheory.Measure.Hausdorff\n' + original
    unstable.write_bytes(updated)
    print('Pesin/Defs/Unstable', hashlib.sha256(original).hexdigest(), hashlib.sha256(updated).hexdigest())
    # The model holonomy proofs use these imports through the full umbrella.
    for stem, extra in {
        'Pesin/Maldonado/Proofs/ChartA1': 'import Mathlib.Probability.Kernel.Defs',
        'Pesin/Maldonado/Proofs/ChartA7': 'import Mathlib.Topology.MetricSpace.Contracting',
        'Pesin/Maldonado/Proofs/UnstableHolonomyScales': 'import Mathlib.Algebra.Order.Field.GeomSum',
        'Pesin/Maldonado/Proofs/FakeCSAffineGraphs': 'import Mathlib.Tactic.Linarith.NNRealPreprocessor',
    }.items():
        path = folder / 'RenormalisationCLT' / (stem + '.lean')
        orig = path.read_bytes().replace(b'\r\n', b'\n')
        changed = extra.encode() + b'\n' + orig
        path.write_bytes(changed)
        print(stem, hashlib.sha256(orig).hexdigest(), hashlib.sha256(changed).hexdigest())
    for stem, imports in ROOTS.items():
        path = folder / 'RenormalisationCLT' / (stem + '.lean')
        orig = path.read_bytes().replace(b'\r\n', b'\n')
        line = b'import Mathlib\n'
        if orig.count(line) != 1:
            raise ValueError(f'Unexpected source header in {path}')
        changed = orig.replace(line, imports.encode())
        print(stem, hashlib.sha256(orig).hexdigest(), hashlib.sha256(changed).hexdigest())
        path.write_bytes(changed)

if __name__ == '__main__':
    source = Path('.lake/packages/RenormalisationCLT')
    dest = Path('.lake/compact-pesin')
    dest.mkdir(parents=True, exist_ok=True)
    for name in ['RenormalisationCLT','ErgodicTheory']:
        shutil.copytree(source/name, dest/name, dirs_exist_ok=True)
    for file in ['lakefile.toml','lake-manifest.json','lean-toolchain']:
        shutil.copyfile(source/file, dest/file)
    compact(dest)
    data = json.loads(Path('lake-manifest.json').read_text())
    pkg = dict(name='RenormalisationCLT', type='path', scope='', dir=dest.resolve().as_posix(),
               configFile='lakefile.toml', inherited=False, manifestFile='lake-manifest.json')
    Path('.lake/compact.json').write_text(json.dumps({'version':data['version'],'packages':[pkg]}))
