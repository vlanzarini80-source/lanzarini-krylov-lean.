import os,subprocess,pathlib,re,concurrent.futures,sys,json
src=pathlib.Path(sys.argv[1]).resolve(); ev=pathlib.Path(sys.argv[2]).resolve(); out=pathlib.Path(sys.argv[3]).resolve()
out.mkdir(exist_ok=True,parents=True)
os.environ['LEAN_PATH']=str(out)+':'+':'.join(str(pathlib.Path(p).resolve()) for p in os.environ.get('LEAN_PATH','').split(':') if p)
order=(src/'dependency-order.txt').read_text().splitlines()
deps={m:{i for line in (src/(m+'.lean')).read_text().splitlines() if line.startswith('import ') for i in line.split()[1:] if i in order} for m in order}
done=set(); pending=set(order); running={}; audit={}; failures={}
def compile(m):
 p=src/(m+'.lean')
 log=ev/(m+'.lean.log')
 with log.open('wb') as f:
  r=subprocess.run(['lean','-o',str(out/(m+'.olean')),str(p)],stdout=f,stderr=subprocess.STDOUT,cwd=src)
 if r.returncode: raise RuntimeError(m+': exit '+str(r.returncode)+'\n'+log.read_text()[-5000:])
 if m.startswith(('Originality05D_', 'Originality06_', 'Originality07_', 'Originality08_', 'Originality09_', 'Originality10_')):
  import shutil
  shutil.copy2(p,ev/p.name)
  shutil.copy2(out/(m+'.olean'),ev/(m+'.olean'))
  expected={'Lanzarini.'+m.split('_')[0]+'.'+n for n in re.findall(r'(?m)^theorem\s+(\w+)',p.read_text())}
  logs=log.read_text()
  found={n:sorted(a.strip() for a in raw.split(',') if a.strip()) for n,raw in re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]",logs)}
  for n in re.findall(r"'([^'\n]+)' does not depend on any axioms",logs):found[n]=[]
  assert expected==set(found),(m,expected,set(found))
  assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in found.values())
  assert not re.search(r"\bsorryAx\b|declaration uses 'sorry'|error:",logs)
  return found
 return {}
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
 while pending or running:
  for m in order:
   if len(running)>=3: break
   if m in pending and deps[m]<=done:
    pending.remove(m);running[pool.submit(compile,m)]=m
  if not running:
   raise RuntimeError(f'dependency deadlock or failed prerequisite: {sorted(pending)}; failures: {failures}')
  finished,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
  for f in finished:
   m=running.pop(f)
   try:
    audit.update(f.result())
   except Exception as e:
    failures[m]=str(e); print(str(e),flush=True); continue
   done.add(m)
   (ev/'originality05d-audit.json').write_text(json.dumps({k:v for k,v in audit.items() if k.startswith('Lanzarini.Originality05D.')},indent=2))
   (ev/'originality06-audit.json').write_text(json.dumps({k:v for k,v in audit.items() if k.startswith('Lanzarini.Originality06.')},indent=2))
   (ev/'originality07-audit.json').write_text(json.dumps({k:v for k,v in audit.items() if k.startswith('Lanzarini.Originality07.')},indent=2))
   (ev/'originality08-audit.json').write_text(json.dumps({k:v for k,v in audit.items() if k.startswith('Lanzarini.Originality08.')},indent=2))
   (ev/'originality09-audit.json').write_text(json.dumps({k:v for k,v in audit.items() if k.startswith('Lanzarini.Originality09.')},indent=2))
   (ev/'originality10-audit.json').write_text(json.dumps({k:v for k,v in audit.items() if k.startswith('Lanzarini.Originality10.')},indent=2))
   print('COMPILED',m,len(done),'/',len(order),'new audits',len(audit),flush=True)
assert not failures, failures
assert len(done)==len(order)==231
assert len(audit)==146,len(audit)
assert sum(k.startswith('Lanzarini.Originality05D.') for k in audit)==65
assert sum(k.startswith('Lanzarini.Originality06.') for k in audit)==25
print('ORIGINALITY05D_BASELINE_KERNEL_AUDIT',65,flush=True)
print('ORIGINALITY06_FULL_KERNEL_AUDIT',25,flush=True)

assert sum(k.startswith('Lanzarini.Originality07.') for k in audit)==17
print('ORIGINALITY07_FULL_KERNEL_AUDIT',17,flush=True)

assert sum(k.startswith('Lanzarini.Originality08.') for k in audit)==10
print('ORIGINALITY08_FULL_KERNEL_AUDIT',10,flush=True)

assert sum(k.startswith('Lanzarini.Originality09.') for k in audit)==18
print('ORIGINALITY09_FULL_KERNEL_AUDIT',18,flush=True)

assert sum(k.startswith('Lanzarini.Originality10.') for k in audit)==11
print('ORIGINALITY10_FULL_KERNEL_AUDIT',11,flush=True)
