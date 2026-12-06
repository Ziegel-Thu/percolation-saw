import os,re,sys,pathlib,subprocess,concurrent.futures as cf
P=pathlib.Path; root=P(__file__).resolve().parent; base=root.parent
lean=base/'first_limit/toolchain/lean-4.32.0-linux/bin/lean'
prj=root/'src'
pkg=base/'lean_check/deps/.lake/packages'
cache=base/'lean_check/cache_build/.lake/packages'
def lib(p): return p/'.lake/build/lib/lean'
pairs=[(prj,root/'oleans')]+[(p,lib(cache/p.name)) for p in sorted(pkg.iterdir()) if p.is_dir()]
for _,o in pairs: o.mkdir(parents=True,exist_ok=True)
env={**os.environ,'LEAN_PATH':':'.join(str(o) for _,o in pairs)}
core=set(str(f.relative_to(lean.parent.parent/'lib/lean').with_suffix('')).replace('/','.') for f in (lean.parent.parent/'lib/lean').rglob('*.olean'))
targets=sys.argv[1:] or ['FlatSupportMeasure']
forced=set(os.environ.get('REBUILD','').split(','))
tasks={}
closure={}
visiting=set()
irroots=set(os.environ.get("IR_FOR","").split(","))
def visit(m,want_ir=False):
 want_ir=want_ir or m in irroots
 if m in core: return set()
 if m in closure: return closure[m]
 if m in visiting: raise ValueError(f'Import cycle: {m}')
 visiting.add(m)
 rel=P(*m.split('.'))
 for s,o in pairs:
  path=s/rel.with_suffix('.lean'); out=o/rel.with_suffix('.olean')
  if path.exists(): break
 else: raise ValueError(f'No pinned source for {m}')
 f=path.read_text()
 rebuild=not out.exists() or m in forced or m in targets or (want_ir and not out.with_suffix(".ir").exists() and re.search(r"^module(?:\s|$)",f,re.M))
 depth=0; stripped=[]; cursor=0
 for x in re.finditer(r'/-|-/|--|\n',f):
  if x.start()<cursor: continue
  if not depth: stripped.append(f[cursor:x.start()])
  y=x[0]; cursor=x.end()
  if y=='--' and not depth:
   i=f.find('\n',cursor); cursor=len(f) if i<0 else i
  elif y=='/-': depth+=1; stripped.append(' ')
  elif y=='-/': depth=max(0,depth-1); stripped.append(' ')
  elif y=='\n': stripped.append('\n')
 if not depth: stripped.append(f[cursor:])
 f=''.join(stripped)
 mods=[]
 for ln in f.splitlines():
  ln=ln.strip()
  if ln in ('','module','prelude'): continue
  mt=re.match(r'(?:(?:public|meta)\s+)*import\s+(.*)$',ln)
  if not mt: break
  mods+= [v for v in mt[1].split() if v not in ('all','as')]
 deps=set()
 for d in mods: deps.update(visit(d,want_ir))
 if rebuild:
  tasks[m]=(s,path,out,deps)
  closure[m]={m}
 else: closure[m]=deps
 visiting.remove(m)
 return closure[m]
for t in [*filter(None,irroots),*filter(None,forced),*targets]: visit(t)
if os.environ.get("PLAN"):
 print(len(tasks), "targets:", targets); sys.exit()
pending=set(tasks); running={}; done=set(); failures=[]; logs=root/'logs'; logs.mkdir(exist_ok=True)
print(len(tasks),'targets to compile',flush=True)
def build(m):
 s,path,out,_=tasks[m]
 out.parent.mkdir(parents=True,exist_ok=True)
 cmd=[str(lean),'-j1','-R',str(s),'-o',str(out),'-i',str(out.with_suffix('.ilean')),str(path)]
 if s.name == "mathlib": cmd[1:1]=["-DautoImplicit=false","-DmaxSynthPendingDepth=3"]
 p=subprocess.run(cmd,cwd=s,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 (logs/(m+'.log')).write_bytes(p.stdout)
 if m=='FlatSupportMeasure': (root/'actual-flat-v2.log').write_bytes(p.stdout)
 if p.returncode:
  for y in (out,out.with_suffix('.ilean'),P(str(out)+'.private'),P(str(out)+'.server')): y.unlink(missing_ok=True)
 return p.returncode
jobs=int(os.environ.get('JOBS',6))
with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
 while pending or running:
  for m in sorted(pending):
   if len(running)>=jobs or failures: break
   if tasks[m][-1]<=done:
    running[pool.submit(build,m)]=m; pending.remove(m)
  if not running: break
  finished,_=cf.wait(running,return_when=cf.FIRST_COMPLETED)
  for fu in finished:
   m=running.pop(fu); rc=fu.result()
   if rc:
    failures.append(m); print('FAIL',m,rc,flush=True); print((logs/(m+'.log')).read_text()[-4000:],flush=True)
   else:
    done.add(m)
    if len(done)%20==0 or m in targets: print(f'[{len(done)}/{len(tasks)}] {m} exit 0',flush=True)
print(f'{len(done)}/{len(tasks)} complete; failures {failures}; pending {len(pending)}')
sys.exit(int(bool(failures or pending)))
