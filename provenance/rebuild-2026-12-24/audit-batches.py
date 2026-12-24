#!/usr/bin/env python3
from pathlib import Path
import re, subprocess, json, time, sys, concurrent.futures, os
project=Path(sys.argv[1]).resolve(); output=Path(sys.argv[2]).resolve(); output.mkdir(parents=True,exist_ok=True)
original_names=re.findall(r'`(Erdos421\.[\w.]+)',(project/'Audit.lean').read_text())
assert len(original_names)==len(set(original_names))==927
owners={}
for f in sorted((project/'Erdos421').glob('*.lean')):
 if f.stem == 'PortCompat': continue
 for m in re.finditer(r'(?m)^(private )?(?:theorem|lemma)\s+(\S+)',f.read_text()):
  if not m[1]:
   n='Erdos421.'+m[2];assert n not in owners;owners[n]=f.stem
assert set(owners)==set(original_names),(len(owners),len(original_names),set(owners)^set(original_names))
groups={}
for n in original_names:groups.setdefault(owners[n],[]).append(n)
def run(task):
 module,names=task
 p=output/(module+'.lean')
 content=f'import Erdos421.{module}\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nrun_elab do\n'
 content+='  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]\n'
 content+='  let names : Array Name := #[\n    '+',\n    '.join('`'+n for n in names)+'\n  ]\n'
 content+='  for name in names do\n    unless (← getEnv).contains name do throwError "Missing declaration: {name}"\n    let axioms ← Lean.collectAxioms name\n    for axiomName in axioms do\n      unless allowed.contains axiomName do throwError "Unapproved axiom {axiomName} in {name}"\n    IO.println s!"AXIOMS {name}: {axioms}"\n    (← IO.getStdout).flush\n'
 content+=f'  IO.println "BATCH PASS: {module}; {len(names)} public theorems"\n'
 p.write_text(content)
 log=output/(module+'.log'); started=time.monotonic()
 try:
  proc=subprocess.run(['lake','env','lean','--trust=0','-DElab.async=false','-DautoImplicit=false',str(p)],cwd=project,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=240,text=True)
  code=proc.returncode; text=proc.stdout
 except subprocess.TimeoutExpired as e:
  code=124;text=(e.stdout or b'').decode(errors='replace') if isinstance(e.stdout,bytes) else e.stdout or ''
 log.write_text(text)
 passed=text.count('AXIOMS Erdos421.')
 return dict(module=module,expected=len(names),checked=passed,exit_code=code,seconds=round(time.monotonic()-started,2))
results=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.environ.get('AUDIT_JOBS','3'))) as ex:
 for result in ex.map(run,groups.items()):
  results.append(result);print(json.dumps(result),flush=True)
  (output/'result.json').write_text(json.dumps(results,indent=2))
assert len(results)==len(groups) and all(r['exit_code']==0 and r['checked']==r['expected'] for r in results), 'Batch failure'
print(f'AUDIT PASS: {sum(r["checked"] for r in results)} public theorems over {len(groups)} module batches',flush=True)
