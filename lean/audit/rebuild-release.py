from pathlib import Path
import os, re, subprocess, datetime, json
r=Path.cwd()
src=r/'q23_build/src'
targets=['ProjMain','Q23ReleaseAcceptance','Q23ProjectFinalAudit','Q23AnnulusCombingCompleteAudit','Q23DualCoverOriginalStatementAudit','Q23TrifurcationOriginalStatementAudit','Q23ThreeExteriorOriginalStatementAudit']
def imports(p):
    s=p.read_text()
    return set(k for line in re.finditer(r'^(?:(?:public|meta)\s+)*import\s+([^\n]+)',s,re.M) for k in line[1].split() if k not in {'all','as'} and not k.startswith('--'))
mods={str(p.relative_to(src).with_suffix('')).replace('/','.'):imports(p) for p in src.rglob('*.lean')}
anc=set()
def visit(m):
    if m in anc or m not in mods: return
    anc.add(m)
    for d in mods[m]: visit(d)
for t in targets: visit(t)
seed={m for m in anc if m.startswith(('RepairCombed','RepairCombingFrame','RepairCombingSwitchFrame','RepairCombingSwitchContract'))}
seed.add('RepairLocalStep')
forced=set(seed)
while True:
    extra={m for m in anc if mods[m]&forced} - forced
    if not extra: break
    forced |= extra
f=r/'q23_build/audits/release-build.log'
with f.open('w') as out:
    print(str(datetime.datetime.now(datetime.timezone.utc)), 'Lean rebuild of:',', '.join(sorted(forced)), flush=True,file=out)
    rc=subprocess.call(['python3','q23_build/compile.py',*targets],env={**os.environ,'JOBS':'4','REBUILD':','.join(sorted(forced))},stdout=out,stderr=subprocess.STDOUT)
    print('Rebuild exit status:',rc,flush=True,file=out)
raise SystemExit(rc)
