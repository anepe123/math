# 從兩端取牌的排列猜想 · Peeling rinds

**33 對牌，交換相鄰兩張，就能多讀出 140,122,807,020 種字串。** 本專案用 Lean 4 從遊戲規則證明這個反例，並判定基準排列在所有 $n\ge 8$ 的最優性。

| 對數 | 基準排列 |
|---|---|
| 8 至 32 | 最優，忽略改名與整列反轉後唯一 |
| 33 | 首次失效 |
| 34 | 再次最優，忽略改名與整列反轉後唯一 |
| 35 以上 | 一次相鄰交換即可嚴格改善 |

[完整判別定理](PeelingRinds/Classification.lean) · [8 至 36 對的最大值與搜尋證明](RESULTS.md) · [任意固定核心的推廣](EXTENSION.md)

Each of $n$ symbols occurs twice. Remove a card from either end and record the symbol until the row is empty. Maximize the number of **distinct output words**. For $n\ge8$, the balanced two-block pattern defined below is optimal exactly for $8\le n\le32$ and $n=34$. The proof is checked in Lean 4.

## 從哪個猜想出發

用 $0,\ldots,n-1$ 各兩張排成一列，每次只能拿最左端或最右端。兩套拿法若讀出相同的號碼串，只計一次。以 $R(w)$ 表示牌列 $w$ 的不同讀法數。

取 $X=(1,2,0,0,1,2)$。從 $B_3=X$ 起，每次在兩端各加一張新牌 $k$，得到 $B_{k+1}=k\, B_k\, k$。令 $k=\lceil n/2\rceil$，把 $B_k$ 接上反轉且每個號碼都加 $k$ 的 $B_{n-k}$，得到基準排列。$n=10$ 時正好是 `4312001234 9876557689`。

[R. K. Guy 於 1987 年記載的問題和範例，見第 964 頁](https://people.math.wisc.edu/~awmille1/res/fun-maa.pdf#page=5) 歸於 Allen J. Schwenk。這裡檢驗的是上述明確定義的延伸，命題為「對每個 $n\ge8$，基準排列都達到最大值」。未取得 [Schwenk 1985 年論文的全文](https://zbmath.org/3908439)，故不主張此延伸涵蓋原文的其他解讀，也未確認結果的首發性。歷史數據可參閱 [OEIS A005675](https://oeis.org/A005675)。

## 反例

下表每一列只交換左區塊的兩張牌，其他位置不變。

| 對數 | 交換的號碼 | 基準讀法數 | 交換後的讀法數 | 增益 |
|---:|:---:|---:|---:|---:|
| 33 | 7 和 6 | 36,892,222,255,475,650,257 | 36,892,222,395,598,457,277 | 140,122,807,020 |
| 36 | 8 和 7 | 2,361,152,746,212,584,366,248 | 2,361,152,746,281,084,147,136 | 68,499,780,888 |

從 1 開始數，33 對的第一列交換第 10、11 張。若改用第二列的交換方式，33 對也會增加 83,068,837,740 種讀法。這個統一的交換法在奇數 $n\ge33$、偶數 $n\ge36$ 都會嚴格改善基準。[`failure_iff_swap`](PeelingRinds.lean) 證明，對所有 $n\ge8$，基準失去全域最優性，恰好等價於把左側相鄰的 8、7 換成 7、8 就能得到讀法數更多的合法牌列。

## 換個核心也會失效嗎？

會。固定任意成對的中央牌列，在兩端逐層加上新的一對牌，作為左區塊。右區塊可任意排列，只需號碼與左區塊互不重疊。當外加層數趨近無窮，且左右長度比趨近 1，就能預先選好兩個號碼。對所有充分大的規模，在左側交換這兩張相鄰的牌就能嚴格增加讀法數。

即使中央牌列隨規模改變，只要核心對數有上限，每個充分大的規模仍有一次有利的相鄰交換。[推廣定理與證明概要](EXTENSION.md) 列出更寬鬆的長度條件，以及固定核心和可變核心的差別。

## 在本機驗證

安裝 [Elan](https://github.com/leanprover/elan) 和 Git 後，在終端機執行下列指令。專案已固定 Lean 與 mathlib 的版本為 `v4.37.1`，並提交依賴鎖定檔。

```sh
git clone https://github.com/anepe123/math.git
cd math
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) 會列印命題和公理依賴。完整判別與推廣定理只用到 Lean 標準公理 `propext`、`Classical.choice`、`Quot.sound` 或其子集。具體數值與有限搜尋使用 `decide +kernel` 驗證。完整建置需驗算 29 組資料，可能要幾分鐘。只看無窮族可執行 `lake build PeelingRinds.Infinite`。若只看核心推廣，則可執行 `lake build PeelingRinds.Asymptotic`。

還可以執行 `lake env leanchecker -v PeelingRinds`。這會逐一載入各模組的依賴，用 Lean 核心重查該模組編譯後的宣告。有限搜尋會在這一步重新驗算。

## 怎麼讀證明

| 檔案 | 內容 |
|---|---|
| [Basic](PeelingRinds/Basic.lean) · [Words](PeelingRinds/Words.lean) | 用有限集合的聯集定義讀法，定義合法性、基準、交換法和猜想。 |
| [Counting](PeelingRinds/Counting.lean) · [Join](PeelingRinds/Join.lean) | 交集的拆分，以及互不共用號碼的兩區塊如何合併計數。 |
| [Mirror](PeelingRinds/Mirror.lean) · [Grid](PeelingRinds/Grid.lean) | 鏡射區間的遞迴和經證明正確的計數表。 |
| [Swap](PeelingRinds/Swap.lean) · [Examples](PeelingRinds/Examples.lean) | 相鄰交換如何改變邊界值。定理 `gain33`、`gain36` 和 `not_conjecture`。 |
| [Ballot](PeelingRinds/Ballot.lean) · [Boundary](PeelingRinds/Boundary.lean) | 用帕斯卡公式及六次有限差分導出增益公式 `gain_formula`。 |
| [Sign](PeelingRinds/Sign.lean) · [Infinite](PeelingRinds/Infinite.lean) | 整數交叉相乘證明增益恆正。定理 `counterexamples` 涵蓋 33 對與所有 35 對以上。 |
| [Certificate](PeelingRinds/Certificate.lean) · [Finite](PeelingRinds/Finite.lean) | 兩側搜尋的正確性及 29 組經核心驗算的有限證書。 |
| [Classification](PeelingRinds/Classification.lean) | `classification` 合併有限搜尋與無窮族，`first_failure` 給出首次失效位置。 |
| [Layers](PeelingRinds/Layers.lean) · [Comparison](PeelingRinds/Comparison.lean) | 找出有利的交換層，並證明增益嚴格為正。 |
| [FixedCore](PeelingRinds/FixedCore.lean) · [Asymptotic](PeelingRinds/Asymptotic.lean) | 任意固定核心的定量界、長度比極限及有界核心的推廣。 |

Lean 命名空間為 `Rinds`。獨立檢查 33 對反例只需匯入 `PeelingRinds.Examples`。
