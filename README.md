# Obscure Conjectures Resolved (Lean 4 + Codex Verified Monorepo)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24647793.svg)](https://doi.org/10.5281/zenodo.24647793)
[![v1.0.0 DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24647794.svg)](https://doi.org/10.5281/zenodo.24647794)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

本仓库持续收集、攻克并形式化验证数学、物理及交叉学科中**冷门、小众、确属开放状态**的小猜想（避开千禧年七大猜想等著名大问题）。
- **Zenodo 永久归档（全部版本总 DOI）**：[`10.5281/zenodo.24647793`](https://doi.org/10.5281/zenodo.24647793)
- **v1.0.0 里程碑版（10 个猜想）DOI**：[`10.5281/zenodo.24647794`](https://doi.org/10.5281/zenodo.24647794)（[Zenodo 页面](https://zenodo.org/records/24647794)）

下列正式收录的已审查结果遵循以下标准。单独列出的主分支预发布结果不计入已审查结果或现有 Release：
1. **文献与开放性核验**：逐字核对原始文献（arXiv / 期刊 / OEIS），确认此前无已发表证明或反例。
2. **完整证明或严格反证**：给出无跳步的数学证明或显式反例构造（含无穷反例族或精确边界刻画）。
3. **机器形式化与独立计算验证**：在纯 **Lean 4**（零 `sorry`、零 `native_decide`、仅标准公理）中形式化核心定理，并配套 Python / C++ 独立复现脚本。
4. **Codex CLI 独立对抗审阅**：正式归档成果经过 Codex CLI 严格对抗审查并获得 `VERDICT: APPROVED`（完整审阅记录留存于各子目录 `codex_review.md`）。

> **全量结构化索引与审阅/采纳核查**：请参阅 [`CONJECTURE_INDEX.md`](CONJECTURE_INDEX.md)（严格区分 `v1.3.0` 已归档 16 项与主分支 `Post-v1.3.0` 预发布 23 项——含第 17 条 AWGN 对角线，逐项列出命题范围、结论、Lean 入口、复现命令、Codex/独立审阅状态与外部采纳状态）。
> **公开采纳与引用实况（2026-12-13 核查）**：[OEIS A393794](https://oeis.org/A393794)（rev. 34）已由原作者 Remco Havenaar 于 2026-11-29 正式更正条目并署名引用本仓库反例 `108910890` 与 Zenodo DOI；其余 11 条相关 OEIS 条目当前尚未引用本仓库。`10.5281/zenodo.24647793` 与 `10.5281/zenodo.24647794` 在 DataCite/OpenAlex 可检索（`citationCount: 0`）。Lean 机器验证与 Codex 对抗审查均**不等同于**期刊同行评审。

---

## 根目录归档校验与快速复现 / Root Release Verification & Reproduction

使用 [`tools/verify_release.py`](tools/verify_release.py) 与不可变清单 [`tools/v1.3.0.json`](tools/v1.3.0.json)（锁定 `v1.3.0` 提交 `82d5c527d0175dc42acdf87b186da31673071e95`，共 16 个目录、136 个文件 SHA-256）在根目录一键复核归档完整性并重编全量 Lean 4 证明：

```bash
# 1. 校验 v1.3.0 全部 136 个文件 SHA-256，并列出 v1.3.0 (16) 与主分支未归档目录 (23)
python3 tools/verify_release.py --list

# 2. 在干净临时目录中从源码重编全部 16 个 v1.3.0 归档 Lean 4.36.0 包
LEAN_NUM_THREADS=2 python3 tools/verify_release.py --lean all

# 3. 负例与完整性回归测试（篡改哈希、缺失/撤回 Codex VERDICT、路径越界、空 Lean 目录、含 sorry 文件等）
python3 -m unittest tools/test_verify_release.py -v

# 4. 可选：在独立 git worktree 中直接针对固定 tag/commit 验证 v1.3.0（确保不受主分支后续提交影响）
git worktree add --detach /tmp/obscure-v130 82d5c527d0175dc42acdf87b186da31673071e95
cp -r tools /tmp/obscure-v130/tools && (cd /tmp/obscure-v130 && LEAN_NUM_THREADS=2 python3 tools/verify_release.py --lean all)
git worktree remove --force /tmp/obscure-v130
```

最新预发布第 19 条 AWGN 正交多面体对角线（`awgn-orthoplex-nineteenth-diagonal`，未纳入 `v1.3.0`）的独立校验命令：

```bash
(cd awgn-orthoplex-nineteenth-diagonal && bash scripts/verify_fixtures.sh && JOBS=2 python3 scripts/verify_lean.py)
```

其余全部 23 项主分支预发布成果的 Lean 入口与复现命令见 [`CONJECTURE_INDEX.md`](CONJECTURE_INDEX.md#2-post-v130-pre-release-main-branch-packages-23-items-including-17th-awgn-diagonal)。

---

## 主分支预发布 / Pre-review results

- [OEIS A359009：直径圆排列的最小奇数阶二边形](oeis-a359009-first-odd-digons/README.md)。对应[原条目](https://oeis.org/A359009)的奇数阶条款：3–233 的奇数阶均无二边形，235 阶恰有 470 个且全部有界。235 阶已有[先前反例](https://github.com/lefttosolve2/open-math-agents/pull/225166)；这里的新结论是最小阶和精确数目。附 Lean、复现脚本和证书。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：237、239、241、243 阶均无二边形](oeis-a359009-odd-orders-237-243/README.md)。四个奇数阶均有独立整数复现、证书和 Lean 证明；不主张第二小奇数阶。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：245–259 的八个奇数阶均无二边形](oeis-a359009-odd-orders-245-259/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：261–267 的四个奇数阶均无二边形](oeis-a359009-odd-orders-261-267/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：269–279 的六个奇数阶均无二边形](oeis-a359009-odd-orders-269-279/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：281–291 的六个奇数阶均无二边形](oeis-a359009-odd-orders-281-291/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：293–299 的四个奇数阶均无二边形](oeis-a359009-odd-orders-293-299/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：301–307 的四个奇数阶均无二边形](oeis-a359009-odd-orders-301-307/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：309–315 的四个奇数阶均无二边形](oeis-a359009-odd-orders-309-315/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：317–323 的四个奇数阶均无二边形](oeis-a359009-odd-orders-317-323/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：325–331 的四个奇数阶均无二边形](oeis-a359009-odd-orders-325-331/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：333–339 的四个奇数阶均无二边形](oeis-a359009-odd-orders-333-339/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：341–347 的四个奇数阶均无二边形](oeis-a359009-odd-orders-341-347/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：349–355 的四个奇数阶均无二边形](oeis-a359009-odd-orders-349-355/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：357–363 的四个奇数阶均无二边形](oeis-a359009-odd-orders-357-363/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：365–371 的四个奇数阶均无二边形](oeis-a359009-odd-orders-365-371/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：373–379 的四个奇数阶均无二边形](oeis-a359009-odd-orders-373-379/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：381–387 的四个奇数阶均无二边形](oeis-a359009-odd-orders-381-387/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：389–395 的四个奇数阶均无二边形](oeis-a359009-odd-orders-389-395/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：397–403 的四个奇数阶均无二边形](oeis-a359009-odd-orders-397-403/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：405–411 的四个奇数阶均无二边形](oeis-a359009-odd-orders-405-411/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：413–419 的四个奇数阶均无二边形](oeis-a359009-odd-orders-413-419/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：421–427 的四个奇数阶均无二边形](oeis-a359009-odd-orders-421-427/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：429–435 的四个奇数阶均无二边形](oeis-a359009-odd-orders-429-435/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：437–443 的四个奇数阶均无二边形](oeis-a359009-odd-orders-437-443/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：445–451 的四个奇数阶均无二边形](oeis-a359009-odd-orders-445-451/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：453–459 的四个奇数阶均无二边形](oeis-a359009-odd-orders-453-459/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：461–467 的四个奇数阶均无二边形](oeis-a359009-odd-orders-461-467/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：469–475 的四个奇数阶均无二边形](oeis-a359009-odd-orders-469-475/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：477–483 的四个奇数阶均无二边形](oeis-a359009-odd-orders-477-483/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：485–491 的四个奇数阶均无二边形](oeis-a359009-odd-orders-485-491/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：493–499 的四个奇数阶均无二边形](oeis-a359009-odd-orders-493-499/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：501–507 的四个奇数阶均无二边形](oeis-a359009-odd-orders-501-507/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：509–515 的四个奇数阶均无二边形](oeis-a359009-odd-orders-509-515/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：517–523 的四个奇数阶均无二边形](oeis-a359009-odd-orders-517-523/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：525–531 的四个奇数阶均无二边形](oeis-a359009-odd-orders-525-531/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：533–539 的四个奇数阶均无二边形](oeis-a359009-odd-orders-533-539/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：541–547 的四个奇数阶均无二边形](oeis-a359009-odd-orders-541-547/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：549–555 的四个奇数阶均无二边形](oeis-a359009-odd-orders-549-555/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：557–563 的四个奇数阶均无二边形](oeis-a359009-odd-orders-557-563/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：565–571 的四个奇数阶均无二边形](oeis-a359009-odd-orders-565-571/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：573–579 的四个奇数阶均无二边形](oeis-a359009-odd-orders-573-579/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：581–587 的四个奇数阶均无二边形](oeis-a359009-odd-orders-581-587/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：589–595 的四个奇数阶均无二边形](oeis-a359009-odd-orders-589-595/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：597–603 的四个奇数阶均无二边形](oeis-a359009-odd-orders-597-603/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：605–611 的四个奇数阶均无二边形](oeis-a359009-odd-orders-605-611/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：613–619 的四个奇数阶均无二边形](oeis-a359009-odd-orders-613-619/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：621–627 的四个奇数阶均无二边形](oeis-a359009-odd-orders-621-627/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：629–635 的四个奇数阶均无二边形](oeis-a359009-odd-orders-629-635/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：637–643 的四个奇数阶均无二边形](oeis-a359009-odd-orders-637-643/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：645–651 的四个奇数阶均无二边形](oeis-a359009-odd-orders-645-651/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：653–659 的四个奇数阶均无二边形](oeis-a359009-odd-orders-653-659/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：661–667 的四个奇数阶均无二边形](oeis-a359009-odd-orders-661-667/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：669–675 的四个奇数阶均无二边形](oeis-a359009-odd-orders-669-675/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：677–683 的四个奇数阶均无二边形](oeis-a359009-odd-orders-677-683/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：685–691 的四个奇数阶均无二边形](oeis-a359009-odd-orders-685-691/README.md)。附 Lean 证明、整数证书和复现脚本；尚未确定第二小的奇数阶反例。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：281 阶的端点限制反例](oeis-a359009-endpoint-blockers-281/README.md)。证明只查与两条原直径共享端点的圆会漏掉符号相反的阻挡圆；这不是二边形反例。附 Lean 证明和整数复验，**待独立审查**。
- [OEIS A359009：1155 阶恰有 2,310 个二边形，且全部有界](oeis-a359009-order-1155-digons/README.md)。证明这 2,310 个旋转与反射像互不相同，并穷尽该阶的二边形；不主张第二小奇数阶。附 Lean、复现脚本和证书。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：106 阶偶数反例](oeis-a359009-even-digon-disproof/README.md)。正 106 边形的直径圆排列至少有 212 个有界二边形，否定原条目的偶数阶等式。附 Lean 证明、复现脚本与证书。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：所有阶二边形的旋转轨道](oeis-a359009-digon-rotation-orbits/README.md)。对任意正 $n$ 边形（$n \ge 3$），每个直径圆二边形有 $n$ 个不同的旋转像，所以 $n \mid T(n,2)$。附 Lean 证明、独立复现与证书。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A359009：每个 $4m$ 阶至少两个二边形旋转轨道](oeis-a359009-two-digon-orbits/README.md)。对每个 $m\ge1$，$T(4m,2)=k(4m)$ 且 $k\ge2$；一个轨道的二边形接触中心，另一个不接触。附 Lean 证明、独立复现与证书。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [OEIS A358746：奇数阶直径圆不会相切](oeis-a358746-odd-diameter-transversality/README.md)。任意奇数阶正多边形中，两条不同直径圆若相交，则交点处的切线不平行。证明覆盖全部奇数阶，不排除三个圆在同一点相交。附 Lean、独立精确复现脚本和证书。**待独立审查**；未纳入 Release 或 Zenodo 归档。

- [A238822：正 $3n$ 边形中等边三角形的偶数阶闭式](oeis-a238822-even-equilateral-triangles/README.md)。证明所有正偶数 $n$ 的计数公式，并解释 $10\mid n$ 时少 $6n$ 个的原因。按原题的有限弦段和顶点集计数，附端到端 Lean 证明、复现脚本和证书。**待独立审查**；不属于原条目的奇数猜想，也未纳入 Release 或 Zenodo 归档。
- [2-14-3 与 14-2-3 的 Wilf 等价](vincular-14-2-3-wilf-equivalence/README.md)。证明 [Beaton–Britt 猜想 6.1(1)](https://arxiv.org/html/2612.16039v1#S6.SS2) 的关键等价（亦为 Baxter–Shattuck 猜想 22(2)）：两类避免排列在任意阶计数相等。附原题端到端 Lean 证明、复现脚本与证书。**待独立审查**；未纳入 v1.3.0 或 Zenodo 归档。
- [23-1-4 避免排列的四统计量联合分布](pattern-23-1-4-four-statistic-equidistribution/README.md)。证明 [Beaton–Britt 猜想 1.4](https://arxiv.org/html/2612.16039v1#S1.SS1)，即 Lin–Fu 猜想 4.2；适用于所有阶，并保留左极小值与上升顶点的精确集合。附 Lean 证明、复现脚本和证书。**待独立审查**；未纳入 v1.3.0 或 Zenodo 归档。
- [带符号根树计数的相邻比值不是全程递增](signed-rooted-tree-ratio-disproof/README.md)。[arXiv:2612.15972v1 问题 1.1](https://arxiv.org/html/2612.15972v1#S1) 的联合单调性问题答案为否：根树比值已有 $3>7/3$ 的下降。原始计数已见旧文献；本条不否定比值上界、最终单调性或森林比值的单独问题。附 Lean、复现脚本和证书，**待独立审查**。
- [直径 5 图的 Wiener 指数：16 顶点反例](wiener-diameter-five-tree-disproof/README.md)。反例总距离为 390，而同阶同直径的树至多 388；证伪 [arXiv:2611.41641v1 §1](https://arxiv.org/html/2611.41641v1#S1) 的有限阶数预测，不涉及其渐近猜想。附 Lean、复现脚本和证书。**待独立审查**。
- [局部反魔术全染色：单圈三部图反例](unicyclic-tripartite-antimagic-disproof/README.md)。证伪 [Lau 的猜想 3.1](https://arxiv.org/html/2612.16288v1#S3)；12 顶点与 57 顶点反例的全染色数均恰为 4；并确定等量挂叶三角形族的精确阈值，附 Lean 证明、复现脚本和证书。**待独立审查**；未纳入 v1.3.0 或 Zenodo 归档。
- [OEIS A238822：正 $3n$ 边形内的等边三角形（正偶数 $n$）](oeis-a238822-even-polygon-triangles/README.md)。证明全部正偶数参数的闭式计数，附闭弦几何的端到端 Lean 证明、复现脚本和证书。**待独立审查**；不是 OEIS 所列奇数猜想的证明，未纳入 v1.3.0 或 Zenodo 归档。
- [OEIS A401089：正 $5n$ 边形弦段中的正五边形计数](oeis-a401089-pentagons-in-5n-gon/README.md)。证明全部四个同余分支，附 Lean 4、精确 Python 复现脚本与证书。**待独立审查**；未纳入 v1.3.0 或 Zenodo 归档。

- [AWGN 正交多面体区间：前五条对角线](awgn-orthoplex-first-five-diagonals/README.md)。针对 [Zlatanov 的猜想 1](https://arxiv.org/abs/2608.25805v1)，证明了 $k\ge 3$、$n-k\in\{1,2,3,4,5\}$ 的高信噪比系数。附 Lean、复现脚本和校验证书。**待独立审查**；其余参数未声称解决，未纳入 v1.3.0 或 Zenodo 归档。
- [AWGN 正交多面体区间：第六条对角线](awgn-orthoplex-sixth-diagonal/README.md)。对所有 $k\ge3$、$n=k+6$，证明有序球面指数能量的极限为 $4k(k-1)$，并用原论文式 (34) 转移到归一化最优 ML 误差。附 Lean、复现脚本和证书。**待独立审查**；未纳入 v1.3.0 或 Zenodo 归档，不声称解决 $n-k\ge7$。
- [AWGN 正交多面体区间：第七条对角线](awgn-orthoplex-seventh-diagonal/README.md)。对所有 $k\ge3$、$n=k+7$，证明有序球面指数能量极限为 $4k(k-1)$，再用原论文式 (34) 转移到归一化最优 ML 误差。附 Lean、复现脚本和证书。**待独立审查**；未纳入 v1.3.0 或 Zenodo 归档，不声称解决 $n-k\ge8$。
- [AWGN 正交多面体区间：第八条对角线](awgn-orthoplex-eighth-diagonal/README.md)。对所有 $k\ge3$、$n=k+8$，证明有序球面指数能量极限为 $4k(k-1)$，再用原论文式 (34) 转移到归一化最优 ML 误差。附 Lean、复现脚本和证书。**待独立审查**；未纳入 v1.3.0 或 Zenodo 归档。
- [AWGN 正交多面体区间：第九条对角线](awgn-orthoplex-ninth-diagonal/README.md)。对所有 $k\ge3$、$n=k+9$，证明有序球面指数能量极限为 $4k(k-1)$，再用原论文式 (34) 转移到归一化最优 ML 误差。附 Lean、复现脚本和证书。**待独立审查**；未纳入 v1.3.0 或 Zenodo 归档。
- [AWGN 正交多面体区间：第十条对角线](awgn-orthoplex-tenth-diagonal/README.md)。对所有 $k\ge3$、$n=k+10$，证明有序球面指数能量极限为 $4k(k-1)$，再用原论文式 (34) 转移到归一化最优 ML 误差。附 Lean、复现脚本和证书。**待独立审查**；未纳入 v1.3.0 或 Zenodo 归档。
- [AWGN 正交多面体区间：第十一条对角线](awgn-orthoplex-eleventh-diagonal/README.md)。对所有 $k\ge3$、$n=k+11$，证明有序球面指数能量极限为 $4k(k-1)$，再用原论文式 (34) 转移到归一化最优 ML 误差。附 Lean、复现脚本和证书。**待独立审查**；未纳入 v1.3.0 或 Zenodo 归档。
- [AWGN 正交多面体区间：第十二条对角线](awgn-orthoplex-twelfth-diagonal/README.md)。对所有 $k\ge3$、$n=k+12$，证明有序球面指数能量极限为 $4k(k-1)$，再用原论文式 (34) 转移到归一化最优 ML 误差。附 Lean、复现脚本和证书。**待独立审查**；未纳入 v1.3.0 或 Zenodo 归档。
- [AWGN 正交多面体区间：第十三条对角线](awgn-orthoplex-thirteenth-diagonal/README.md)。对所有 $k\ge3$、$n=k+13$，证明有序球面指数能量极限为 $4k(k-1)$，再用原论文式 (34) 转移到归一化最优 ML 误差。附 Lean、复现脚本和证书。**待独立审查**；未纳入 v1.3.0 或 Zenodo 归档。
- [AWGN 正交多面体区间：第十四条对角线](awgn-orthoplex-fourteenth-diagonal/README.md)。对所有 $k\ge3$、$n=k+14$，证明有序球面指数能量极限为 $4k(k-1)$，再用原论文式 (34) 转移到归一化最优 ML 误差。附 Lean、复现脚本和证书。**待独立审查**；未纳入 v1.3.0 或 Zenodo 归档。
- [AWGN 正交多面体区间：第十六条对角线](awgn-orthoplex-sixteenth-diagonal/README.md)。对所有 $k\ge3$、$n=k+16$，证明有序球面指数能量极限为 $4k(k-1)$；利用原论文式 (34) 转移到归一化最优 ML 误差。附 Lean、独立脚本和证书。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [AWGN 正交多面体区间：第十七条对角线](awgn-orthoplex-seventeenth-diagonal/README.md)。对所有 $k\ge3$、$n=k+17$，证明有序球面指数能量极限为 $4k(k-1)$，用原论文式 (34) 转移到归一化最优 ML 误差。附 Lean、复现脚本和证书。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [AWGN 正交多面体区间：第十八条对角线](awgn-orthoplex-eighteenth-diagonal/README.md)。对所有 $k\ge3$、$n=k+18$，证明有序球面指数能量极限为 $4k(k-1)$，再用原论文式 (34) 转移到归一化最优 ML 误差。附 Lean、复现脚本和证书。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [AWGN 正交多面体区间：第十九条对角线](awgn-orthoplex-nineteenth-diagonal/README.md)。对所有 $k\ge3$、$n=k+19$，证明有序球面指数能量极限为 $4k(k-1)$，再用原论文式 (34) 转移到归一化最优 ML 误差。附 Lean、复现脚本和证书。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [AWGN 正交多面体区间：第二十条对角线](awgn-orthoplex-twentieth-diagonal/README.md)。对所有 $k\ge3$、$n=k+20$，证明有序球面指数能量极限为 $4k(k-1)$，再用原论文式 (34) 转移到归一化最优 ML 误差。附 Lean、复现脚本和证书。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [AWGN 正交多面体区间：第二十一条对角线](awgn-orthoplex-twenty-first-diagonal/README.md)。对所有 $k\ge3$、$n=k+21$，证明有序球面指数能量极限为 $4k(k-1)$，再用原论文式 (34) 转移到归一化最优 ML 误差。附 Lean、复现脚本和证书。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [AWGN 正交多面体区间：猜想 1 的完整参数范围](awgn-orthoplex-intermediate-conjecture/README.md)。对每个固定 $n\ge4$ 及全部 $3\le k\le n-1$，证明有序球面指数能量最小值的极限为 $4k(k-1)$；以论文已证明的式 (34) 转移到归一化最优 ML 误差。附 Lean、复现脚本和证书。**待独立审查**；未纳入 Release 或 Zenodo 归档。
- [AWGN 正交多面体区间：有限信噪比的定量上界](awgn-orthoplex-dyadic-rate/README.md)。用二进尺度给出最优软能量从上方逼近 $4k(k-1)$ 的显式界 $O((\log s)^2/s)$，其中 $s=n\gamma/4$；不主张匹配的下界速率。附 101 个 Lean 模块的严格编译、公理审计和有理数复现。**待独立审查**；未纳入 Release 或 Zenodo。
- [AWGN 正交多面体区间：第十五条对角线](awgn-orthoplex-fifteenth-diagonal/README.md)。对所有 $k\ge3$、$n=k+15$，证明有序球面指数能量极限为 $4k(k-1)$，再用原论文式 (34) 转移到归一化最优 ML 误差。附 Lean、复现脚本和证书。**待独立审查**；未纳入 v1.3.0 或 Zenodo 归档。

- [OEIS A280940 = A384225：因子和对称图的子部件与 2-稠密因子块](oeis-a280940-sigma-subparts/README.md)。证明全部正整数的逐行等式，附端到端 Lean 证明、独立复现脚本及证书。**待独立审查**；未纳入 v1.3.0 或 Zenodo 归档。

## 已攻克并入库猜想总览 / Resolved Conjectures Index

| # | 目录 / 猜想名称 | 领域 | 原始来源 | 结论 | 机器验证 | Codex 审阅 |
| :-: | :--- | :--- | :--- | :---: | :--- | :---: |
| 1 | [`oeis-a393794-1089-fixed-points`](oeis-a393794-1089-fixed-points/)<br>1089 变换不动点唯一性猜想 | 初等数论 / 数字动力系统 | Remco Havenaar (Feb 2026), [OEIS A393794](https://oeis.org/A393794) | **证伪 (Disproved)** | 纯 Lean 4（全 $n \ge 5$ 无穷反例族 + 提升定理）+ C++ 穷举 $[0, 10^9-1]$ | ✅ APPROVED |
| 2 | [`oeis-a182220-ead-max-sources`](oeis-a182220-ead-max-sources/)<br>外延无环有向图最大源点数猜想（全部 6 条开放猜想） | 组合数学 / 有向图论 | Karttunen (2013), Hurt (2014), Barry (2017), Ji (2021), Pol (2021), Krivilev (Aug 2026), [OEIS A182220](https://oeis.org/A182220) | **证明 (Proved)** | 纯 Lean 4（完整充要刻画 + 全部 6 条猜想含二叉树高度定理）+ Python | ✅ APPROVED |
| 3 | [`oeis-a278528-flavius-sieve-algorithm`](oeis-a278528-flavius-sieve-algorithm/)<br>Flavius 约瑟夫筛迭代算法猜想 | 数论算法 / 组合筛法 | Mikhail Kurkov (May 2025), [OEIS A278528](https://oeis.org/A278528) | **证明并强化 (Proved & Strengthened)** | 纯 Lean 4（直接对接字面筛定义 + 幸存者带符号排名）+ C++ $10^7$ 压测 | ✅ APPROVED |
| 4 | [`icg-energy-maximisation-p2q3`](icg-energy-maximisation-p2q3/)<br>整循环图 $n=p^2q^3$ 图能量极大化猜想 | 谱图论 / 代数图论 | Diego G. Roldán (Apr 2026), [arXiv:2604.09491](https://arxiv.org/abs/2604.09491) Conj. 1.3 | **证明并强化 (Proved & Strengthened)** | 2,900+ 行纯 Lean 4（全相异素数 $p\ge 2, q\ge 3$ 唯一极大 + $q=2$ 精确双极大紧性）+ Python | ✅ APPROVED |
| 5 | [`qubit-midpoint-entanglement-distribution`](qubit-midpoint-entanglement-distribution/)<br>单比特中点纠缠分发猜想（定性主猜想 + 定量 Negativity） | 量子信息 / 数学物理 | Masajada, Fellous-Asiani & Streltsov (*Phys. Rev. A* 113, 052414, 2026 / [arXiv:2506.06089](https://arxiv.org/abs/2506.06089)) Eq. (6) | **定性主猜想完整证明 + 定量 Negativity 严格证伪** | 纯 Lean 4（主定理 9 条代数核心 + 21 项纯整数复平方和对偶 SDP 证书 $\frac{1}{15} > \frac{1}{16}$）+ Python | ✅ APPROVED |
| 6 | [`oeis-a132411-bala-qseries`](oeis-a132411-bala-qseries/)<br>Peter Bala 稀疏 $q$-级数恒等式猜想 | $q$-级数 / 分拆组合 | Peter Bala (May 2025), [OEIS A132411](https://oeis.org/A132411) | **证明 (Proved)** | 纯 Lean 4（无分母形式幂级数 + Euler/Jacobi/Gauss 同余，`-DwarningAsError=true` 零告警）+ Python | ✅ APPROVED |
| 7 | [`oeis-a033955-prime-remainder-sum`](oeis-a033955-prime-remainder-sum/)<br>素数余数和下界与唯一不动点猜想 | 初等数论 / 素数分布 | Alonso del Arte (Jul 2026), [OEIS A033955](https://oeis.org/A033955) | **证明 (Proved)** | 纯 Lean 4（纯自然数 Erdős 中心二项式法 + 14 段 4-素数梯子，`-DwarningAsError=true` 零告警）+ Python | ✅ APPROVED |
| 8 | [`distance-laplacian-brouwer-disproof`](distance-laplacian-brouwer-disproof/)<br>距离 Laplacian & 无符号 Laplacian 的 Brouwer 型猜想 | 谱图论 / 矩阵论 | Alhevaz 等 (2021) $D^Q$ 非路猜想；Zhou–Wang–Chai (2025) / Huang (Jun 2026, [arXiv:2606.06945](https://arxiv.org/abs/2606.06945)) $D^L$ 猜想 | **双料证伪 (Simultaneous Disproof)** | 3,084 行纯 Lean 4（Rayleigh 商 + Schur–Horn $\Omega(n^3)$ 双料反证，`-DwarningAsError=true` 零告警）+ Python 有理 Ky Fan 证书 | ✅ APPROVED |
| 9 | [`augmented-sombor-turan-conjecture`](augmented-sombor-turan-conjecture/)<br>增广 Sombor 指数 $k$-部图 Turán 极大化猜想 | 极值图论 / 化学图论 | Xu–Das–Bera (Jul 2026), [arXiv:2606.26509](https://arxiv.org/abs/2606.26509) Conj. 4.1 | **证明并勘误 (Proved + 2 Formula Typos Corrected)** | 4,441 行纯 Lean 4（零微积分精确平方和平衡法 + 修正论文印刷公式 2 处笔误，`-DwarningAsError=true` 零告警）+ Python | ✅ APPROVED |
| 10 | [`remoteness-minimizing-segment-trees`](remoteness-minimizing-segment-trees/)<br>给定段长序列树的 Remoteness 极小化猜想 | 极值图论 / 树距离参数 | Allie–Du Preez–Hefty–Mafunda (Nov 2026), [arXiv:2611.27685](https://arxiv.org/abs/2611.27685) Conj. 4.4 | **证伪 (Disproved)** | 5 模块纯 Lean 4（3 个 3-分支树反例 $n=125/211/580$，全 1,082 声明仅标准公理，`-DwarningAsError=true` 零告警）+ Python + 2-参数族不可行性定理 | ✅ APPROVED |
| 11 | [`oeis-a309012-16th-power-inversions`](oeis-a309012-16th-power-inversions/)<br>16 次幂剩余逆序数奇偶同余猜想（全部 3 条同余） | 初等数论 / 代数数论 | 孙智伟 (Zhi-Wei Sun, Jul 2019), [OEIS A309012](https://oeis.org/A309012) | **证明 (Proved)** | 12,475 行 7 模块纯 Lean 4（零 Mathlib，全 2,144 声明仅标准公理，Paley 差集 + Eisenstein + Chebyshev 精确二进分半法，`-DwarningAsError=true` 零告警）+ Python 验证至 $p \le 2000$ | ✅ APPROVED |
| 12 | [`hs-grothendieck-kcbs-bounds`](hs-grothendieck-kcbs-bounds/)<br>KCBS 五边形任意维秩一投影量子上下文性界猜想 | 量子基础 / 希尔伯特空间算子理论 | 吴盛俊 (Shengjun Wu, Nov 2026), [arXiv:2611.24604](https://arxiv.org/abs/2611.24604) Conj. 2（秩一情形） | **秩一情形完整证明 (Rank-One Case Proved + Sharp 3D Witness)** | 2,350+ 行纯 Lean 4（任意有限/无限维希尔伯特空间秩一投影 + 显式三维 KCBS 五边形紧性见证，全 790 声明仅标准公理，`-DwarningAsError=true` 零告警；高秩投影与 Eq. (20) 明确标为仍开放）+ Python | ✅ APPROVED |
| 13 | [`signed-circulant-spectral-radius-disproof`](signed-circulant-spectral-radius-disproof/)<br>有符号循环图 $C_{8m}(1,2)$ 周期-8 谱半径全局最优猜想 | 谱图论 / 矩阵分析 | Vaibhav Suvagiya (Sep 2026), [arXiv:2607.17343v2](https://arxiv.org/abs/2607.17343) §12.3 Conj. 28 | **全 $m \ge 4$（乃至全 $m \ge 1$）证伪 (Disproved for All $m \ge 1$)** | 3,200+ 行纯 Lean 4（$10 \times 10$ KYP 秩-9 纯整系数平方和证明全 $m \ge 1$ 严格谱界 + $n=32$ 整数 Gram-残差证书，全 592 文件内声明仅标准公理，`-DwarningAsError=true` 零告警）+ Python 有理 $LDL^T$ | ✅ APPROVED |
| 14 | [`quantum-trine-discrimination-bound`](quantum-trine-discrimination-bound/)<br>量子三态判别 Trine 上界猜想（全混合态 + 先验加权推广） | 量子信息 / 非交换优化 | Mihály Weiner (Sep 2026), [arXiv:2609.17920v1](https://arxiv.org/abs/2609.17920) Conj. 6.3 | **完整证明并推广 (Proved for All Mixed States + Weighted Bound)** | 5 模块纯 Lean 4（$\mathbb{Z}[\sqrt{3}][\mathbb{Z}_2*\mathbb{Z}_2*\mathbb{Z}_2]$ 4 次非交换 SOS 通用 POVM + 无分数 Bareiss $LDL^T$，全 556 声明仅标准公理，`-DwarningAsError=true` 零告警）+ 手写有限维/von Neumann 归约 + Python | ✅ APPROVED |
| 15 | [`self-orthogonal-mds-conjectures`](self-orthogonal-mds-conjectures/)<br>欧几里得自正交 MDS 码两项猜想（Conj. 1 充要分类 + Conj. 2 扩展 GRS / 全奇素数 / $q=9$） | 编码理论 / 有限几何 | Shu Liu (Nov 2026), [arXiv:2611.30048v1](https://arxiv.org/abs/2611.30048) Conj. 1 & 2 | **Conj. 1 完整充要分类（$q \ge 16$ 证伪，$q=4,8$ 证明）+ Conj. 2 全扩展 GRS / 全奇素数 / $q=9$ 证明** | 2 份独立纯 Lean 4（$q=16,64$ 显式反例、正则超卵形障碍、平移超卵形无穷族代数、扩展 GRS 矩阵级主定理与 $\mathbb{F}_3/\mathbb{F}_7/\mathbb{F}_9$ 实例，全 713 声明仅标准公理，`-DwarningAsError=true` 零告警）+ Python | ✅ APPROVED |
| 16 | [`oeis-a400778-mirror-curve-loops`](oeis-a400778-mirror-curve-loops/)<br>单环镜面曲线 / Kolam 计数 $T(m, n)$ 全部 6 条猜想 | 计数组合 / 代数图论 | Karan Sharma (Nov 9 / rev. Nov 23, 2026), [OEIS A400778](https://oeis.org/A400778) | **全部 6 条猜想完整证明并加强 (All 6 Proved & Strengthened)** | 14,837 行 10 模块纯 Lean 4（从几何定义经 BEST 定理 → 有向矩阵树 → Knuth Schur 补 → 平面图对偶 → 主行列式定理 → 6 条猜想，全 2,949 声明仅标准公理，`warningAsError=true` 零告警）+ Python 精确整数核验全 47 项 OEIS 内联数据 | ✅ APPROVED |

---

## 快速复现 / Quick Verification

所有 Lean 4 证明均基于独立纯 Lean 4 核心（测试版本 `v4.36.0`，**零 Mathlib 依赖**，秒级编译）：

```bash
# 1. OEIS A393794
lean oeis-a393794-1089-fixed-points/lean/Disproof.lean
python3 oeis-a393794-1089-fixed-points/scripts/verify.py

# 2. OEIS A182220
lean oeis-a182220-ead-max-sources/lean/OEISA182220.lean
python3 oeis-a182220-ead-max-sources/scripts/verify_small.py

# 3. OEIS A278528
lean oeis-a278528-flavius-sieve-algorithm/lean/OEISA278528.lean
g++ -O3 -std=c++17 oeis-a278528-flavius-sieve-algorithm/scripts/verify_sieve.cpp -o /tmp/verify_sieve && /tmp/verify_sieve

# 4. ICG(p^2 q^3) Energy Maximisation (arXiv:2604.09491)
lean icg-energy-maximisation-p2q3/lean/Proof.lean
python3 icg-energy-maximisation-p2q3/scripts/verify.py

# 5. Midpoint Qubit Entanglement Distribution (Phys. Rev. A 113, 052414 / arXiv:2506.06089)
lean qubit-midpoint-entanglement-distribution/lean/Verify.lean
python3 qubit-midpoint-entanglement-distribution/scripts/verify_all.py

# 6. OEIS A132411 (Peter Bala Sparse q-Series Identity)
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true oeis-a132411-bala-qseries/lean/Proof.lean
python3 oeis-a132411-bala-qseries/scripts/verify.py

# 7. OEIS A033955 (Prime Remainder Sum Lower Bound & Unique Fixed Point)
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true oeis-a033955-prime-remainder-sum/lean/OEISA033955.lean
python3 oeis-a033955-prime-remainder-sum/scripts/verify.py

# 8. Distance Laplacian & Signless Laplacian Brouwer-Type Conjectures (Alhevaz 2021 & arXiv:2606.06945)
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true distance-laplacian-brouwer-disproof/lean/Disproof.lean
python3 distance-laplacian-brouwer-disproof/scripts/verify_disproof.py

# 9. Augmented Sombor Index Turán Conjecture (Xu-Das-Bera, arXiv:2606.26509 Conj. 4.1)
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true augmented-sombor-turan-conjecture/lean/Proof.lean
python3 augmented-sombor-turan-conjecture/scripts/verify.py

# 10. Remoteness-Minimizing Trees with Prescribed Segment Sequences (Allie et al., arXiv:2611.27685 Conj. 4.4)
(cd remoteness-minimizing-segment-trees && lake build)
python3 remoteness-minimizing-segment-trees/scripts/verify_disproof.py

# 11. OEIS A309012 (Zhi-Wei Sun's Parity Conjecture for 16th-Power Residue Inversions)
(cd oeis-a309012-16th-power-inversions && lake build)
python3 oeis-a309012-16th-power-inversions/scripts/verify_a309012.py

# 12. Arbitrary-Dimension Rank-One KCBS Bound (Shengjun Wu, arXiv:2611.24604v1 Conj. 2)
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true hs-grothendieck-kcbs-bounds/lean/Verify.lean
python3 hs-grothendieck-kcbs-bounds/scripts/verify_numerical.py

# 13. Signed Circulant C_{8m}(1,2) Spectral Radius Disproof (Vaibhav Suvagiya, arXiv:2607.17343v2 Conj. 28)
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true signed-circulant-spectral-radius-disproof/lean/Disproof.lean
python3 signed-circulant-spectral-radius-disproof/scripts/verify.py

# 14. Quantum Trine State-Discrimination Bound (Mihály Weiner, arXiv:2609.17920v1 Conj. 6.3)
(cd quantum-trine-discrimination-bound/lean && lake build)
python3 quantum-trine-discrimination-bound/scripts/verify.py

# 15. Self-Orthogonal MDS Code Conjectures (Shu Liu, arXiv:2611.30048v1 Conj. 1 & 2)
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true self-orthogonal-mds-conjectures/lean/Conj1_Complete.lean
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true self-orthogonal-mds-conjectures/lean/Conj2_ExtendedGRS.lean
python3 self-orthogonal-mds-conjectures/scripts/verify.py

# 16. OEIS A400778 Single-Loop Mirror Curves / Kolam Designs (All 6 Conjectures, Karan Sharma)
(cd oeis-a400778-mirror-curve-loops && lake build)
python3 oeis-a400778-mirror-curve-loops/scripts/verify.py
```

*持续更新中……新攻克并经 Lean 4 与 Codex 审阅通过的猜想将不断提交至本总仓库。*
