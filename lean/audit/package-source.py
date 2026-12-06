from pathlib import Path
import hashlib, json, re, shutil, sys, zipfile
w=Path.cwd()
base=w/'q23_workspace/Q23_Lean_Handoff_20261201'
src=w/'q23_build/src'
state=sys.argv[1]
if state not in ['checkpoint','verified']: raise SystemExit(2)
is_verified=state=='verified'
name='Q23_Complete_Verified_Lean_20261204' if is_verified else 'Q23_Final_Application_Checkpoint_20261204'
stage=w/'q23_checkpoint'/name
if stage.exists(): shutil.rmtree(stage)
stage.mkdir()
if is_verified:
    by_mod={str(p.relative_to(src).with_suffix('')).replace('/','.'):p for p in src.rglob('*.lean')}
    passed=set()
    def select(m):
        if m in passed or m not in by_mod: return
        p=by_mod[m]
        passed.add(m)
        to=stage/'src'/p.relative_to(src)
        to.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(p,to)
        for ln in re.findall(r'^(?:(?:public|meta)\s+)*import\s+([^\n]+)',p.read_text(),re.M):
            for dep in ln.split('--',1)[0].split():
                select(dep)
    for root in ['Q23ReleaseAcceptance','Q23ProjectFinalAudit',
                 'Q23AnnulusCombingCompleteAudit','Q23ThreeExteriorOriginalStatementAudit',
                 'Q23TrifurcationOriginalStatementAudit','Q23DualCoverOriginalStatementAudit',
                 'RepairCombedDiskOriginalCheck']:
        select(root)
    for p in src.rglob('LICENSE'):
        if (stage/'src'/p.relative_to(src)).parent.is_dir():
            shutil.copy2(p,stage/'src'/p.relative_to(src))
    print(len(passed),'Lean files in transitive source closure')
else:
    shutil.copytree(src,stage/'src',ignore=shutil.ignore_patterns('*.olean','*.ilean','*.ir','*.tmp','*.bak'))
for f in ['lean-toolchain','lake-manifest.json','lakefile.toml']:
    shutil.copy2(base/'lean_new'/f,stage)
shutil.copytree(base/'manuscript-tex',stage/'manuscript',ignore=shutil.ignore_patterns('.gitignore'))
(stage/'audit').mkdir()
for path in [base/'REMAINING_LEAVES.md',*sorted((w/'q23_build/audits').glob('*')),*sorted((w/'q23_build/review').glob('*.md')),*sorted((w/'q23_build/review').glob('*.log'))]:
    shutil.copy2(path,stage/'audit'/path.name)
for log in (w/'q23_build/logs').glob('*.log'):
    if log.name.startswith(('ProjMain','Q23ReleaseAcceptance','Q23ProjectFinalAudit','Q23AnnulusCombingCompleteAudit','Q23DualCoverOriginalStatementAudit','Q23ThreeExteriorOriginalStatementAudit','Q23TrifurcationOriginalStatementAudit','RepairCombed','RepairCombingFrameContract','RepairCombingSwitchFrame','RepairHarrisAlternatingCounterexample')):
        shutil.copy2(log,stage/'audit'/log.name)
# For reproducibility retain the original Lake config and add release and local
# modules to the library mapping. Only requested release roots are built below.
lake=(stage/'lakefile.toml').read_text()
mods=sorted(str(p.relative_to(stage/'src').with_suffix('')).replace('/','.') for p in (stage/'src').rglob('*.lean'))
# Restrict implicit module mapping to actual verified package source. Lake hashes
# and toolchain are kept separately from the raw Lean build audits.
lake=lake.split('roots =',1)[0]+'roots = '+json.dumps(mods)+'\n'
(stage/'lakefile.toml').write_text(lake)
shutil.copy2(w/'q23_build/compile.py',stage/'audit/used-compile.py')
shutil.copy2(w/'q23_checkpoint/package_release.py',stage/'audit/package-source.py')
shutil.copy2(w/'q23_checkpoint/rebuild_release.py',stage/'audit/rebuild-release.py')
if is_verified:
    log=(stage/'audit/Q23ReleaseAcceptance.log').read_text()
    assert log.count('Accepted transitive axioms for ')>=25 and 'sorryAx' not in log
    assert 'sorryAx' not in (stage/'audit/ProjMain.log').read_text()
    lines='Q23 主定理验收通过。原入口文件与原交接包逐字节一致，独立验收文件重新明确写出原定理的结论并引用 ProjMain；所有列出的目标只依赖 Lean 的标准公理 propext、Classical.choice、Quot.sound。'
else:
    lines='Q23 最后一步的工作快照，不是最终通过包。ProjMain 仍依赖未闭合的梳理到真实路径应用；以日志为准，图构造的有些源码可能还在修改。'
(stage/'README.md').write_text(f'''# Q23 Lean 证明源码

{lines}

- 原主定理入口：`src/ProjMain.lean` 的 `Q23.quenched_connective_constant`。
- 独立验收：`src/Q23ReleaseAcceptance.lean`。`audit/REMAINING_LEAVES.md` 是最初 21 项清单，状态栏历史，不能当成最终状态；最新以 release audit 为准。
- 原来拆出来的 `finite_alternating_crossing` 不成立，反例见 `src/RepairHarrisAlternatingCounterexample.lean`。修正为把原／对偶出口放在同一个几何边界上的证明；原主定理和临界结论不变。快照保留历史源码，验收只针对实际指定声明的传递依赖，同一模块中未被调用的历史声明不算已证明。
- 最后一条真实路径应用的逐段原文对照见 `audit/RepairCombedDiskFidelity.md`。原稿在 `manuscript/`。

## 复验（源码包，不附缓存）
固定 Lean `v4.32.0`，Mathlib commit `81a5d257c8e410db227a6665ed08f64fea08e997`；依赖锁见 `lake-manifest.json`。将原交接包的 `environment/lean-dependencies-sources.tar.gz` 解到本项目顶层，以复用原来的 `.lake/packages/`；也可准备同一 Mathlib commit 及锁定依赖。
检查 `sha256sum -c SHA256SUMS`（macOS 可用 `shasum -a 256 -c SHA256SUMS`），然后构建指定源目标 `lake build +Q23ReleaseAcceptance`，不要把无关的草稿模块当成验收目标。包中验收日志来自固定工具链直接重编 Lean 模块，不把缓存本身当作证明；`audit/used-compile.py` 留存验收环境的底层命令。
''')
for artifact in (stage/'audit').iterdir():
    if artifact.suffix in ('.log','.txt','.md'):
        data=artifact.read_text(errors='replace')
        data=data.replace(str(w)+'/','').replace('/q23_build/src/','src/')
        artifact.write_text(data)
with (stage/'SHA256SUMS').open('w') as f:
    for p in sorted(stage.rglob('*')):
        if p.is_file() and p.name!='SHA256SUMS':
            print(hashlib.sha256(p.read_bytes()).hexdigest(), '', p.relative_to(stage),file=f)
out=w/'output'/f'{name}.zip'
with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED,compresslevel=7) as z:
    for p in sorted(stage.rglob('*')):
        if p.is_file(): z.write(p,f'{name}/{p.relative_to(stage)}')
with zipfile.ZipFile(out) as z: assert z.testzip() is None
print(hashlib.sha256(out.read_bytes()).hexdigest(),out)
