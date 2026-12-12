import Std

namespace PentagonEvenOrbit
set_option maxRecDepth 32768
set_option pp.maxSteps 200

def phi20 : List Int := [1,0,-1,0,1,0,-1,0,1]
def phi60 : List Int := [1,0,1,0,0,0,-1,0,-1,0,-1,0,0,0,1,0,1]

def coeffStep (p r : List Int) : List Int :=
  let t := p.length - 1
  (0 :: r.take (t-1)).zipWith (fun a b => a-r.getLast!*b) (p.take t)

def encode (r : List Int) : Int := r.foldr (fun a b => a+128*b) 0

def powers (D : Nat) : Array (List Int) :=
  let p := if D == 1 then phi20 else phi60
  let basis := 1 :: List.replicate (p.length-2) 0
  ((List.range (20*D)).foldl
    (fun (r,a) _ => (coeffStep p r,a.push r)) (basis,#[])).2

def domain (D : Nat) : List Nat := (List.range (10*D-1)).map (·+1)

def val (D : Nat) (ps : Array Int) (k e : Nat) : Int :=
  let n := 20*D
  ps[(8*D*k+e)%n]! + ps[(8*D*k+n-e)%n]!

def computeVals (D : Nat) : Array (Array Int) :=
  let ps := ((powers D).toList.map encode).toArray
  ((List.range 5).map (fun k => ((List.range (10*D)).map
    (fun e => val D ps k e)).toArray)).toArray

def vals20 : Array (Array Int) := #[
#[2, -562915595779840, -4397778075647, -562949951324160, -4397778075648, 0, 4397778075648, 562949951324160, 4397778075647, 562915595779840],
#[8795556184062, 1125865549201280, 4398046511103, 34359738240, 268419072, 0, -268419072, -34359738240, -4398046511103, -1125865549201280],
#[-8796093022208, -562984313159680, -4398046527487, -562915597877120, -16383, 0, 16383, 562915597877120, 4398046527487, 562984313159680],
#[536870912, 34361835520, 4398046527488, 562949953421440, 4397778092032, 0, -4397778092032, -562949953421440, -4398046527488, -34361835520],
#[-32768, -2097280, -268435457, 562881236041600, -268419073, 0, 268419073, -562881236041600, 268435457, 2097280]
]

def vals60 : Array (Array Int) := #[
#[2, -40567295087372687673423132884992, -316931992870099122448618209281, 40564819056178390024029005152384, 316912648876393672062995021825, -40564819207303340847825783095296, -316912650057057345975860854784, -2475880078570197599842729984, -19342813041776472757354496, -151106504079791792062336, 1, -40567294936266183593631340822656, -316912650057057345975860854785, 40567294936256960221628847882368, 633825298933451018038855876609, 0, -633825298933451018038855876609, -40567294936256960221628847882368, 316912650057057345975860854785, 40567294936266183593631340822656, -1, 151106504079791792062336, 19342813041776472757354496, 2475880078570197599842729984, 316912650057057345975860854784, 40564819207303340847825783095296, -316912648876393672062995021825, -40564819056178390024029005152384, 316931992870099122448618209281, 40567295087372687673423132884992],
#[633825300114114700747814731776, 40567295087381911608409938984960, -316893306063279837995931303937, -40564818905062662572200356217088, 316931994050690743166029529088, 81134590174754598718883120546048, 316931992870171180042656153600, -40564819056178389461079049634048, -316912648876393667664680091649, 40564819207303340847894500474880, 316912650057057350373907365888, 2475880078570760515438510080, 19342813113829668748787712, 151115726888878693416960, 1180519563123373375488, 0, -1180519563123373375488, -151115726888878693416960, -19342813113829668748787712, -2475880078570760515438510080, -316912650057057350373907365888, -40564819207303340847894500474880, 316912648876393667664680091649, 40564819056178389461079049634048, -316931992870171180042656153600, -81134590174754598718883120546048, -316931994050690743166029529088, 40564818905062662572200356217088, 316893306063279837995931303937, -40567295087381911608409938984960],
#[-633863985740342360085312307202, -2476031203521584380938027008, 316912647695802046947268771842, -40564819358419068299723149410176, -316931992870171184440971083776, -4951760157141521099594399744, -316931992870171184440702664704, -40564819358419068299688789671936, 316912647695802051345315282945, 40564819056169166651992148279424, -316931992870171180042656153601, -40567295087372688236373086306432, -4398046511103, -34359738240, -268419072, 0, 268419072, 34359738240, 4398046511103, 40567295087372688236373086306432, 316931992870171180042656153601, -40564819056169166651992148279424, -316912647695802051345315282945, 40564819358419068299688789671936, 316931992870171184440702664704, 4951760157141521099594399744, 316931992870171184440971083776, 40564819358419068299723149410176, -316912647695802046947268771842, 2476031203521584380938027008],
#[38685626227668133590597632, 2476031194298212378445086720, 316912651237648971091587104768, 40564819207312564219931357347840, -316912648876321610070642147329, -40564819056178388898129096212608, 316931992870171184440702664705, 40567295087381911045494347399296, 1180591620717679738879, 151115727451828648935296, 19342813113834066795298816, 2475880078570760549796151424, 316912650057057350373907365889, -2475880069346825562990051456, -633844641746492794511344812034, 0, 633844641746492794511344812034, 2475880069346825562990051456, -316912650057057350373907365889, -2475880078570760549796151424, -19342813113834066795298816, -151115727451828648935296, -1180591620717679738879, -40567295087381911045494347399296, -316931992870171184440702664705, 40564819056178388898129096212608, 316912648876321610070642147329, -40564819207312564219931357347840, -316912651237648971091587104768, -2476031194298212378445086720],
#[-8796093022208, -562984313159680, -72057594306363392, -9223372036856872960, -1180591620717411319808, -151115727451828646838400, -19342813113834066795298817, 40564819207294116912873334636672, 19342813041772074442424321, -81129638263481730871923505627264, -4398046511104, 81129638263481730308939192467584, -19342813113829668748787713, -40564819207303340284910191509632, 19341632522213349383979009, 0, -19341632522213349383979009, 40564819207303340284910191509632, 19342813113829668748787713, -81129638263481730308939192467584, 4398046511104, 81129638263481730871923505627264, -19342813041772074442424321, -40564819207294116912873334636672, 19342813113834066795298817, 151115727451828646838400, 1180591620717411319808, 9223372036856872960, 72057594306363392, 562984313159680]
]

def vals (D : Nat) := if D==1 then vals20 else vals60

def v (vs : Array (Array Int)) (k e : Nat) : Int := vs[k]![e]!

def pows20 : Array Int := #[1, 128, 16384, 2097152, 268435456, 34359738368, 4398046511104, 562949953421312, 4397778092031, 562915595779968, -1, -128, -16384, -2097152, -268435456, -34359738368, -4398046511104, -562949953421312, -4397778092031, -562915595779968]

def pows60 : Array Int := #[1, 128, 16384, 2097152, 268435456, 34359738368, 4398046511104, 562949953421312, 72057594037927936, 9223372036854775808, 1180591620717411303424, 151115727451828646838272, 19342813113834066795298816, 2475880078570760549798248448, 316912650057057350374175801344, 40564819207303340847894502572032, -316912648876393667664680075265, -40564819056178389461079049633920, 316931992870171180042656153601, 40567295087381911045459987660928, 1180591620717411303423, 151115727451828646838144, 19342813113834066795282432, 2475880078570760549796151296, 316912650057057350373907365888, 40564819207303340847860142833664, -316912648876393672062726586369, -40564819056178390024029003055232, 316931992870099122448618225665, 40567295087372687673423132885120, -1, -128, -16384, -2097152, -268435456, -34359738368, -4398046511104, -562949953421312, -72057594037927936, -9223372036854775808, -1180591620717411303424, -151115727451828646838272, -19342813113834066795298816, -2475880078570760549798248448, -316912650057057350374175801344, -40564819207303340847894502572032, 316912648876393667664680075265, 40564819056178389461079049633920, -316931992870171180042656153601, -40567295087381911045459987660928, -1180591620717411303423, -151115727451828646838144, -19342813113834066795282432, -2475880078570760549796151296, -316912650057057350373907365888, -40564819207303340847860142833664, 316912648876393672062726586369, 40564819056178390024029003055232, -316931992870099122448618225665, -40567295087372687673423132885120]

def pows (D : Nat) : Array Int := if D==1 then pows20 else pows60

set_option maxHeartbeats 0 in
theorem powsAgree20 : (pows 1).toList = (powers 1).toList.map encode := by decide +kernel

set_option maxHeartbeats 0 in
theorem powsAgree60 : (pows 3).toList = (powers 3).toList.map encode := by decide +kernel

def packedAgrees (D k : Nat) : Bool :=
  let ps := pows D
  (List.range (10*D)).all fun e => v (vals D) k e == val D ps k e

set_option maxHeartbeats 0 in
theorem packedVals1_0 : packedAgrees 1 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem packedVals1_1 : packedAgrees 1 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem packedVals1_2 : packedAgrees 1 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem packedVals1_3 : packedAgrees 1 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem packedVals1_4 : packedAgrees 1 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem packedVals3_0 : packedAgrees 3 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem packedVals3_1 : packedAgrees 3 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem packedVals3_2 : packedAgrees 3 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem packedVals3_3 : packedAgrees 3 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem packedVals3_4 : packedAgrees 3 4 = true := by decide +kernel

def pairKey (vs : Array (Array Int)) (e : Nat) : Int := v vs 1 e-v vs 4 e

def firstTarget (vs : Array (Array Int)) (c d e : Nat) : Int :=
  (v vs 1 c-v vs 4 c)+(v vs 2 d-v vs 3 d)+(v vs 3 e-v vs 2 e)

def secondTarget (vs : Array (Array Int)) (c d e : Nat) : Int :=
  (v vs 3 c-v vs 2 c)+(v vs 2 d-v vs 3 d)+(v vs 1 e-v vs 4 e)

def fits (D a b : Nat) : Bool :=
  a <= b+4*D && b <= a+4*D && 4*D <= a+b && a+b <= 16*D

def contained (D a b c d e : Nat) : Bool :=
  fits D a b && fits D b c && fits D c d && fits D d e && fits D e a

def four (vs : Array (Array Int)) (a b c d e : Nat) : Int :=
  v vs 0 a+v vs 1 b+v vs 2 c+v vs 3 d+v vs 4 e

def fourConj (vs : Array (Array Int)) (a b c d e : Nat) : Int :=
  v vs 0 a+v vs 4 b+v vs 3 c+v vs 2 d+v vs 1 e

def fourShift (vs : Array (Array Int)) (a b c d e : Nat) : Int :=
  v vs 4 a+v vs 0 b+v vs 1 c+v vs 2 d+v vs 3 e

def fourConjShift (vs : Array (Array Int)) (a b c d e : Nat) : Int :=
  v vs 1 a+v vs 0 b+v vs 4 c+v vs 3 d+v vs 2 e

theorem forced_keys (vs : Array (Array Int)) (a b c d e : Nat)
    (hf : four vs a b c d e = 0) (hg : fourConj vs a b c d e = 0)
    (hs : fourShift vs a b c d e = 0) (ht : fourConjShift vs a b c d e = 0) :
    pairKey vs a = firstTarget vs c d e ∧ pairKey vs b = secondTarget vs c d e := by
  unfold four fourConj fourShift fourConjShift at *
  unfold pairKey firstTarget secondTarget
  omega

def mean (vs : Array (Array Int)) (a b c d e : Nat) : Int :=
  v vs 0 a+v vs 0 b+v vs 0 c+v vs 0 d+v vs 0 e

def rotations (t : List Nat) : List (List Nat) :=
  (List.range 5).map fun i => t.drop i ++ t.take i

def complement (D : Nat) (t : List Nat) : List Nat := t.map (fun x => 10*D-x)

def pairedRotations (D : Nat) (t : List Nat) : List (List Nat) :=
  rotations t ++ rotations (complement D t)

def generic (D : Nat) : List (List Nat) :=
  ((List.range (D+1)).map (·+D)).flatMap fun u =>
    let t := [u,4*D-u,6*D-u,5*D,2*D+u]
    pairedRotations D t ++ pairedRotations D t.reverse

def triples : List (Nat × Nat × Nat) :=
  [(4,12,22),(6,12,20),(8,14,24),(12,10,6),(9,13,19),
   (6,10,15),(10,12,15),(10,15,24),(12,15,20)]

def expected (D : Nat) : List (List Nat) :=
  if D==3 then triples.flatMap (fun (a,b,c) => pairedRotations D [a,b,c,c,b]) else []

inductive KeyTree where
  | empty
  | node (key : Int) (offset : Nat) (left right : KeyTree)

def tree20 : KeyTree :=
 (KeyTree.node (0) 5 (KeyTree.node (-4398314946560) 8 (KeyTree.node (-562846876303360) 3 (KeyTree.node (-1125865551298560) 9 KeyTree.empty KeyTree.empty) KeyTree.empty) (KeyTree.node (-536838145) 6 KeyTree.empty KeyTree.empty)) (KeyTree.node (562846876303360) 7 (KeyTree.node (4398314946560) 2 (KeyTree.node (536838145) 4 KeyTree.empty KeyTree.empty) KeyTree.empty) (KeyTree.node (1125865551298560) 1 KeyTree.empty KeyTree.empty)))

def tree60 : KeyTree :=
 (KeyTree.node (0) 15 (KeyTree.node (-316951335683285014109451452417) 24 (KeyTree.node (-81127162383403159548423753957504) 11 (KeyTree.node (-81134590325870326170711767384448) 25 (KeyTree.node (-121694457470785071719818006102144) 21 KeyTree.empty KeyTree.empty) (KeyTree.node (-81129638263472506373952384270720) 7 KeyTree.empty KeyTree.empty)) (KeyTree.node (-40564819358419067173788884926592) 17 (KeyTree.node (-40567295087381912171394252144640) 29 KeyTree.empty KeyTree.empty) (KeyTree.node (-40564818905053439200163499344128) 3 KeyTree.empty KeyTree.empty))) (KeyTree.node (-316893306063207780401624940545) 2 (KeyTree.node (-316931991689435439739122515970) 8 (KeyTree.node (-316931995231282363883440848896) 26 KeyTree.empty KeyTree.empty) (KeyTree.node (-316912650057057354771953876992) 20 KeyTree.empty KeyTree.empty)) (KeyTree.node (-19340452002650226010603521) 14 (KeyTree.node (-38685626227659337497575425) 18 KeyTree.empty KeyTree.empty) KeyTree.empty))) (KeyTree.node (40564818905053439200163499344128) 27 (KeyTree.node (316912650057057354771953876992) 10 (KeyTree.node (38685626227659337497575425) 12 (KeyTree.node (19340452002650226010603521) 16 KeyTree.empty KeyTree.empty) (KeyTree.node (316893306063207780401624940545) 28 KeyTree.empty KeyTree.empty)) (KeyTree.node (316931995231282363883440848896) 4 (KeyTree.node (316931991689435439739122515970) 22 KeyTree.empty KeyTree.empty) (KeyTree.node (316951335683285014109451452417) 6 KeyTree.empty KeyTree.empty))) (KeyTree.node (81129638263472506373952384270720) 23 (KeyTree.node (40567295087381912171394252144640) 1 (KeyTree.node (40564819358419067173788884926592) 13 KeyTree.empty KeyTree.empty) (KeyTree.node (81127162383403159548423753957504) 19 KeyTree.empty KeyTree.empty)) (KeyTree.node (121694457470785071719818006102144) 9 (KeyTree.node (81134590325870326170711767384448) 5 KeyTree.empty KeyTree.empty) KeyTree.empty))))

def seek (x : Int) : KeyTree → Option Nat
  | .empty => none
  | .node k e l r =>
    if x == k then some e else if x < k then seek x l else seek x r

def lookup (D : Nat) (x : Int) : Option Nat :=
  seek x (if D==1 then tree20 else tree60)

def collisionFree (D : Nat) : Bool :=
  let vs := vals D
  (domain D).all fun a => lookup D (pairKey vs a) == some a

def recoveredPair (D : Nat) (vs : Array (Array Int)) (c d e : Nat) :
    Option (Nat × Nat) := do
  let a ← lookup D (firstTarget vs c d e)
  let b ← lookup D (secondTarget vs c d e)
  return (a,b)

def tailPairs (D c : Nat) : List (Nat × Nat) :=
  ((domain D).filter (fits D c)).flatMap fun d =>
    ((domain D).filter (fits D d)).map fun e => (d,e)

def recoveredRow (D c : Nat) : List (List Nat) :=
  let vs := vals D
  (tailPairs D c).filterMap fun (d,e) =>
    (recoveredPair D vs c d e).map fun (a,b) => [a,b,c,d,e]

def isExtra (D : Nat) (vs : Array (Array Int)) (t : List Nat) : Bool :=
  match t with
  | [a,b,c,d,e] =>
    contained D a b c d e && !(a==b && a==c && a==d && a==e) &&
      mean vs a b c d e != 0 && !(generic D).contains t
  | _ => false

def actualZero (vs : Array (Array Int)) (t : List Nat) : Bool :=
  match t with
  | [a,b,c,d,e] => four vs a b c d e == 0
  | _ => false

def checked (D c : Nat) : Bool :=
  let rows := recoveredRow D c
  let xs := rows.filter (isExtra D (vals D))
  let ex := (expected D).filter (fun t => t[2]! == c)
  rows.all (actualZero (vals D)) && xs.length == ex.length &&
    xs.all ex.contains && ex.all xs.contains

theorem lookup_complete {D a : Nat} (hc : collisionFree D = true) (ha : a ∈ domain D) :
    lookup D (pairKey (vals D) a) = some a := by
  have hh := (List.all_eq_true.mp hc) a ha
  exact beq_iff_eq.mp hh

theorem recovered_complete {D a b c d e : Nat}
    (hc : collisionFree D = true)
    (ha : a ∈ domain D) (hb : b ∈ domain D) (hd : d ∈ domain D) (he : e ∈ domain D)
    (hcd : fits D c d = true) (hde : fits D d e = true)
    (h1 : pairKey (vals D) a = firstTarget (vals D) c d e)
    (h2 : pairKey (vals D) b = secondTarget (vals D) c d e) :
    [a,b,c,d,e] ∈ recoveredRow D c := by
  unfold recoveredRow
  apply List.mem_filterMap.mpr
  have hp : (d,e) ∈ tailPairs D c := List.mem_flatMap.mpr
    ⟨d,List.mem_filter.mpr ⟨hd,hcd⟩,List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,hde⟩,rfl⟩⟩
  refine ⟨(d,e), hp, ?_⟩
  simp [recoveredPair,← h1,← h2,lookup_complete hc ha, lookup_complete hc hb]

theorem checked_consequence {D c : Nat} (hc : checked D c = true) :
    (∀ t ∈ recoveredRow D c, actualZero (vals D) t = true) ∧
      (∀ t ∈ recoveredRow D c, isExtra D (vals D) t = true → t ∈ expected D) ∧
      (∀ t ∈ expected D, t[2]! = c →
        t ∈ recoveredRow D c ∧ isExtra D (vals D) t = true) := by
  unfold checked at hc
  simp only [Bool.and_eq_true_iff] at hc
  refine ⟨List.all_eq_true.mp hc.1.1.1, ?_, ?_⟩
  · intro t ht he
    have hm := List.mem_filter.mpr ⟨ht,he⟩
    have hs := List.all_eq_true.mp hc.1.2 t hm
    exact (List.mem_filter.mp (List.contains_iff_mem.mp hs)).1
  · intro t ht htc
    have hm : t ∈ (expected D).filter (fun r => r[2]! == c) :=
      List.mem_filter.mpr ⟨ht,beq_iff_eq.mpr htc⟩
    have hs := List.all_eq_true.mp hc.2 t hm
    exact List.mem_filter.mp (List.contains_iff_mem.mp hs)

def parity (xs : List (List Nat)) (p : Nat) : Nat :=
  (xs.filter fun t => t.all fun x => x%2==p).length

theorem parity_and_uniqueness :
    (expected 3).length=90 ∧ parity (expected 3) 0=40 ∧ parity (expected 3) 1=10 ∧
    (expected 3).Nodup := by decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option pp.maxSteps 200

theorem collisionFree20 : collisionFree 1 = true := by decide +kernel
theorem collisionFree60 : collisionFree 3 = true := by decide +kernel

end PentagonEvenOrbit
