# Q2.3：二维超临界渗流簇上的自避行走

研究证明稿，v2，2026 年 11 月 25 日。

[阅读论文 PDF](Q23_connective_constant_proof_v2.pdf) · [LaTeX 主文件](q23_proof.tex)

本仓库收录论文及编译所需源码。数学陈述和证明以论文为准。

正文由 `q23_proof.tex` 与四个章节文件组成，`mesh_switch.pdf` 是正文插图。`make_mesh_figure.py` 可重新生成插图，需要 Python 和 matplotlib；直接编译论文无需运行该脚本。

## 编译

需要 XeLaTeX、latexmk，以及字体 Noto Serif CJK SC、Noto Sans CJK SC、DejaVu Sans Mono。

```sh
mkdir -p build
latexmk -xelatex -interaction=nonstopmode -halt-on-error -outdir=build q23_proof.tex
```

编译结果位于 `build/q23_proof.pdf`。仓库根目录的 PDF 保留原始交付版本。
