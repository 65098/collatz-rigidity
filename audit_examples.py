"""Finite interface regressions. Run from the project root via lake env python3."""
import subprocess

query = """import CollatzResearch
#eval ((List.range 64).all fun x => (List.range 13).all fun d =>
  CrossScale.run x d == ScaleVariance.run d x && CrossScale.run x d == OverlapShift.run d x &&
  Clock24.odds x d == ScaleVariance.odds d x && Clock24.odds x d == OverlapShift.cnt d x &&
  TriplePath.orbit x d == OrdinaryFirst.path x d && CrossScale.run x d == ProgressionCuts.run BandPair.T x d)
#eval (WordClasses.key 3 4 == WordClasses.key 3 5 && CrossScale.run 5 1 > 5)
#eval (Competition.intBudget 0 0 7 (-1) == 0 && Competition.intBudget 0 0 7 0 == 1)
#eval (Competition.signedCount 10 0 1 5 0 4 (-2) == 1 && Competition.cumulative 10 0 1 5 0 4 (-5) == 0)
#eval (WordClasses.energy 5 4 0 id == 0 && WordClasses.energy 5 4 3 id == 225)
#eval (CrossScale.run 19 4 == CrossScale.run 56 4 && CrossScale.run 19 3 != CrossScale.run 56 3 &&
  CrossScale.run 19 2 == CrossScale.run 176 2 && CrossScale.run 19 1 != CrossScale.run 176 1)
"""
p = subprocess.run(['lean','--stdin'], input=query, text=True, stdout=subprocess.PIPE)
if p.returncode or p.stdout.splitlines() != ['true'] * query.count('#eval'):
    raise SystemExit('Finite interface regression failed\n' + p.stdout)
print('832 clock comparisons and five boundary checks passed')
