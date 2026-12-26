# 換掉中間幾張牌，能一直保持最優嗎？

**只要中央可變動的對數有固定上限，就不能。** 這裡考慮兩區塊使用不同號碼，左區塊在核心外逐層加對，左右長度比趨近 1 的情形。右區塊內部可以任意排列。

## 一次交換就能嚴格改善

令 $z$ 為固定的核心，號碼 $0,\ldots,b-1$ 各出現兩次。在它兩端依序加上 $t$ 對新牌，得到左區塊

$$
L_t=(b+t-1,\ldots,b+1,b)\ z\ (b,b+1,\ldots,b+t-1).
$$

右區塊 $w$ 不與 $L_t$ 共用號碼。以 $R$ 表示從兩端逐張取牌時能讀出的不同字串數。

存在只取決於核心的 $a>b$ 和門檻 $t_0$。對所有 $t\ge t_0$，只要 $1000\,|w|\le1001\,|L_t|$，把 $L_t$ 左半部相鄰的 $(a+1,a)$ 換成 $(a,a+1)$，整列的 $R$ 就嚴格增加。**固定的是牌的號碼**，它們與最左端的距離會隨著 $t$ 改變。這個充分條件也涵蓋空的右區塊。

| 想驗證的結論 | Lean 定理 |
|---|---|
| 左核心的號碼都小於 $b$，各至多出現兩次，右區塊可任意排列 | [`fixed_core`](PeelingRinds/FixedCore.lean) |
| 兩區塊都是成對牌列，交換前後皆合法 | [`fixed_core_legal`](PeelingRinds/FixedCore.lean) |
| 當 $t\to\infty$ 且 $\lvert w\rvert/\lvert L_t\rvert\to1$，同一組號碼最終都適用 | [`asymptotic_swap`](PeelingRinds/Asymptotic.lean) |
| 核心也能隨規模改變，只要核心對數有固定上限 | [`bounded_cores`、`bounded_asymptotic_swap`](PeelingRinds/Asymptotic.lean) |

最後一列的門檻可統一選取，交換的號碼可以因核心而異。因為每個 $b$ 對應的合法核心都是兩份 $0,\ldots,b-1$ 的排列，對數有上限時只需取有限多個門檻的最大值。

## 如何找到交換位置

用 $U(p,q)$ 表示在核心左側加 $p$ 張遞減的新牌、右側加 $q$ 張遞增的新牌，兩側都從最靠近核心的 $b$ 開始。令 $I(p,q)$ 為 $U(p,q)$ 與 $U(q,p)$ 的共同讀法數，$J(p,q)=R(U(p,q))-I(p,q)$ 為前者獨有的讀法數。這兩個量在離開對角線時都滿足[帕斯卡遞迴](PeelingRinds/Mirror.lean)。

我們要找一層 $r\ge1$，使下列兩個量滿足 $100F\ge501K$ 且 $F>0$。

$$
K=\max\{J(r,r+1),J(r+1,r)\},\qquad F=I(r+1,r+2).
$$

如果核心是回文，兩列互為反轉，故 $K=0$，直接取 $r=1$。其餘情況分兩步。

1. **控制獨有讀法。** 令 $d=|z|$、$S=2^{d-1}$、$M_r=\binom{2r}{r}$。在核心一側接上互異的新牌時，[Polynomial](PeelingRinds/Polynomial.lean) 以多項式控制讀法損失和共同讀法數。[Barrier](PeelingRinds/Barrier.lean) 用同樣滿足帕斯卡遞迴的二項式係數之差，把邊界的誤差界推到對角線旁。[`exclusive_estimates`](PeelingRinds/Estimates.lean) 因而證明，對充分大的 $r$，兩個方向的 $J$ 都滿足 $1999\,S M_r\le1000\,J\le2001\,S M_r$。
2. **保留八項共同讀法。** 令 $P_s=J(s,s+1)+J(s+1,s)$。展開 $I$ 的遞迴，丟掉非負的餘項，[`eight_bound`](PeelingRinds/Layers.lean) 得到 $F\ge\sum_{j=0}^7 c_j P_{r-j}$，其中 $(c_0,\ldots,c_7)=(1,2,5,14,42,132,429,1430)$。代入第一步的上下界和 $M_r\le4^j M_{r-j}$，便得到所需的 $100F\ge501K$。這是 [`good_layer`](PeelingRinds/Layers.lean) 的關鍵。

## 交換後為何一定更好

取 $a=b+r$、$p=t-r-2$、$q=p+|w|$。因為兩區塊的號碼互不重疊，[`replacement_gain`](PeelingRinds/FixedCore.lean) 證明右區塊對這次交換增益的影響只取決於長度。令

$$
T_i=\binom{p+q+1}{q+i}-\binom{p+q+1}{q+i+1}.
$$

從兩側邊界同時作歸納，[`compare_frames`](PeelingRinds/Comparison.lean) 給出增益下界

$$
R(\text{交換後})-R(\text{交換前})\ \ge\ -K T_0+(F-2K)T_1.
$$

當 $p\le q$ 且 $100(q+2)\le301(p+1)$ 時，$T_1>0$ 且 $100T_0<301T_1$。若 $K>0$，配合 $100F\ge501K$ 即得嚴格正值。若 $K=0$，只需 $F>0$。兩種情況均由 [`gain_positive`](PeelingRinds/Comparison.lean) 處理。

選定 $r$ 後，取 $t_0=1000(d+r+2)$ 就足以從前面的長度條件推出這些不等式。這個門檻只用來保證存在性，特定核心可能在小得多的規模就能改進。[主問題的精確判別](README.md) 另有獨立證明。

[回到專案首頁](README.md) · [查看 8 至 36 對的最優值](RESULTS.md)
