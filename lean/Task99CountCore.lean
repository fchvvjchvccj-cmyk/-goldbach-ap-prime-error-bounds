import Task99Arithmetic

namespace GoldbachResearch.Task99.Count

/-- 整数上下界按原检查器的十进制定点尺度解释。 -/
structure Mass where
  lo : Nat := 0
  hi : Nat := 0
  deriving Inhabited, Repr, DecidableEq

def Mass.add (b c : Mass) : Mass := ⟨b.lo + c.lo, b.hi + c.hi⟩

/-- 将平方后的尾数向外舍入，避免显式构造有数十亿位的幂。 -/
def squareBox (b : ProductBox) : ProductBox :=
  let lo := b.lower * b.lower
  let hi := b.upper * b.upper
  let s := lo.log2 - 96
  ⟨lo / 2 ^ s, (hi + (2 ^ s - 1)) / 2 ^ s, b.exponent + b.exponent + s⟩

def amplified (n : Nat) : Nat → ProductBox
  | 0 => ⟨n, n, 0⟩
  | k + 1 => squareBox (amplified n k)

/-- 放大对数后取整数位，再把两端向外除回原尺度。只在窗口端点和高次素数幂底数处调用。 -/
def logMass (n : Nat) : Mass :=
  if n ≤ 1 then {} else
    let b := amplified n 32
    ⟨b.logLower / 2 ^ 32, b.logUpper / 2 ^ 32 + 1⟩

/-- 普通素数只加一，高次素数幂单独累加素数底数的对数。 -/
structure Bin where
  primes : Nat := 0
  powers : Mass := {}
  deriving Inhabited

def Bin.mass (b : Bin) (left right : Mass) : Mass :=
  ⟨b.primes * left.lo + b.powers.lo, b.primes * right.hi + b.powers.hi⟩

def Bin.record (b : Bin) (n f : Nat) : Bin :=
  if f = n then { b with primes := b.primes + 1 }
  else { b with powers := b.powers.add (logMass f) }

def recordAt (q n f : Nat) (bins : Array Bin) : Array Bin :=
  if f = 1 then bins else bins.modify (n % q) (fun b => b.record n f)

def collect (w : Nat → Nat) (q : Nat) : Nat → Nat → Array Bin → Array Bin
  | 0, _, bins => bins
  | k + 1, u, bins => collect w q k (u + 1) (recordAt q (u + 1) (w (u + 1)) bins)

def lookup {α : Type} [Inhabited α] (xs : Array α) (i : Nat) : α := xs[i]?.getD default

abbrev BinSource := Nat → Nat → Nat → Array Bin

abbrev Hit := Nat × Nat

def pushHit (w : Nat → Nat) (n : Nat) (es : List Hit) : List Hit :=
  let f := w n
  if f = 1 then es else (n,f) :: es

def consume (q stop : Nat) : List Hit → Array Bin → Array Bin
  | [], bins => bins
  | (n,f) :: es, bins =>
    if stop < n then bins else consume q stop es (recordAt q n f bins)

def gatherHits (w : Nat → Nat) (start : Nat) : Nat → List Hit → List Hit
  | 0, tail => tail
  | k+1, tail => gatherHits w start k (pushHit w (start+k) tail)

/-- 每 64 个整数只保存一个跳点后缀，相邻页共享尾部。 -/
def pageHits (w : Nat → Nat) (base size i : Nat) (tail : List Hit) : List Hit :=
  gatherHits w (base+1+i*64) (min 64 (size-i*64)) tail

def indexByWeight (w : Nat → Nat) (base size : Nat) : Array (List Hit) :=
  ((List.range' 0 (size/64+1)).scanr (pageHits w base size) []).toArray

def makeIndex (base size : Nat) : Array (List Hit) :=
  let divisors := sieveDivisors (base+1) size (base+size).sqrt
  let w := blockWeight (base+1) size divisors
  indexByWeight w base size

def fromIndex (base size : Nat) (idx : Array (List Hit)) (q l width : Nat) : Array Bin :=
  if base ≤ l ∧ l+width ≤ base+size then
    let hits := (lookup idx ((l-base)/64)).dropWhile (fun e => e.1 ≤ l)
    consume q (l+width) hits (Array.replicate q {})
  else collect directWeight q width l (Array.replicate q {})

def advance (w : BinSource) (q l width : Nat) (old : Array Mass) : Array Mass :=
  let bins := w q l width
  let left := logMass l
  let right := logMass (l+width)
  Array.ofFn fun i : Fin q => (lookup old i).add ((lookup bins i).mass left right)

def passes (q d l r : Nat) (old next : Array Mass) : Bool :=
  (List.range q).all fun a => if a.Coprime q then
    massWindowOK (lookup old a).lo (lookup next a).hi d l r else true

/-- 核验一个窗口；判据过宽时保留原累计值，把试探步长折半。 -/
def tryWidth (w : BinSource) (q d l : Nat) (old : Array Mass) :
    Nat → Nat → Option (Nat × Array Mass)
  | 0, _ => none
  | fuel+1, width =>
    if width = 0 then none else
    let next := advance w q l width old
    if passes q d l (l+width) old next then some (width, next)
    else if width = 1 then none else tryWidth w q d l old fuel (width/2)

def stride (d l : Nat) := max 1 (min (l/4) (7*d*l.sqrt/8))

def sweep (w : BinSource) (q d stop : Nat) : Nat → Nat → Array Mass → Option (Array Mass)
  | 0, l, old => if l = stop then some old else none
  | fuel+1, l, old =>
    if l = stop then some old else
    let width := min (stop-l) (stride d l)
    match tryWidth w q d l old (width.log2+1) width with
    | none => none
    | some (step, next) => sweep w q d stop fuel (l+step) next

/-- 状态按模数 7,9,…,99 排列，只保存每个剩余类的两个累计整数。 -/
abbrev Totals := Array (Array Mass)

def initial : Totals := #[]

def countTotient (q : Nat) := (List.range q).countP (fun a => q.Coprime a)

def modulus (i : Nat) := 2*i+7

/-- 各模数复用当前物理段的筛表。返回成功后整张筛表即可释放。 -/
def advanceChunk (l width : Nat) (old : Totals) : Option Totals :=
  let w := fromIndex l width (makeIndex l width)
  let parts := Array.ofFn fun i : Fin 47 =>
    let q := modulus i
    sweep w q (countTotient q) (l+width) (width+1) l (lookup old i)
  if (List.range 47).all (fun i => (parts[i]?.join).isSome) then
    some (parts.map (fun p => p.getD #[]))
  else none

def runChunks (limit blockSize : Nat) : Nat → Nat → Totals → Bool
  | 0, l, _ => decide (limit ≤ l)
  | fuel+1, l, old =>
    if limit ≤ l then true else
    let width := min blockSize (limit-l)
    match advanceChunk l width old with
    | none => false
    | some next => runChunks limit blockSize fuel (l+width) next

def checkPrefix (limit : Nat) (blockSize : Nat := 65536) : Bool :=
  let width := max 1 blockSize
  runChunks limit width ((limit-1)/width+1) 1 initial

/-- 内核只求当前窗口中实际用到的权重，避免展开整段筛表的数组更新。 -/
def kernelBins (q l width : Nat) : Array Bin :=
  collect directWeight q width l (Array.replicate q {})

def modulusStep (q l width : Nat) (old : Array Mass) : Option (Array Mass) :=
  sweep kernelBins q (countTotient q) (l+width) (width+1) l old

/-- 单个模数在段间传递累计上下界，沿用原检查器的物理段边界与折半判据。 -/
def runModulus (limit blockSize q : Nat) : Nat → Nat → Array Mass → Bool
  | 0, l, _ => decide (limit ≤ l)
  | fuel+1, l, old =>
    if limit ≤ l then true else
    let width := min blockSize (limit-l)
    match modulusStep q l width old with
    | none => false
    | some next => runModulus limit blockSize q fuel (l+width) next

def checkOneModulus (limit blockSize i : Nat) : Bool :=
  let width := max 1 blockSize
  runModulus limit width (modulus i) ((limit-1)/width+1) 1 #[]

end GoldbachResearch.Task99.Count
