import Mathlib
import Conjectures.Goldbach.B13BoundedStepProductSaving
import Conjectures.Cuts.Task200cb2ac309d434301f1b1c2
import Conjectures.Goldbach.FareyInitialSieveLower
import Conjectures.Goldbach.FrontierNoSiegelZero
import Conjectures.Goldbach.UnconditionalMinorFiveSixths

namespace Conjectures.Goldbach.ChenCubicResidueSummands

open scoped Classical

noncomputable section

def Chen (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2

def Compatible (n : ℕ) : Prop :=
  ∃ a b : ℕ, a < 91 ∧ b < 91 ∧ (a * (a + 2) * b * (b + 2)).Coprime 91 ∧
    Nat.mod (a + b) 91 = Nat.mod n 91 ∧
    (∃ u : ℕ, Nat.mod (u ^ 3) 7 = Nat.mod a 7) ∧
    (∃ v : ℕ, Nat.mod (v ^ 3) 13 = Nat.mod b 13)

def Represented (n : ℕ) : Prop :=
  ∃ p q : ℕ, Chen p ∧ Chen q ∧ p + q = n ∧
    (∃ u : ℕ, Nat.mod (u ^ 3) 7 = Nat.mod p 7) ∧
    (∃ v : ℕ, Nat.mod (v ^ 3) 13 = Nat.mod q 13)

/-- One quality parameter excludes quadratic real zeros at every conductor below
the chosen level. The lower endpoint of the zero interval is included. -/
theorem no_quadratic_exceptional_zero :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ P : ℝ, 3 ≤ P →
      ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ P → ∀ χ : DirichletCharacter ℂ q, χ^2 = 1 →
      ∀ β : ℝ, 1-κ/Real.log P ≤ β → β < 1 → χ.LFunction (β:ℂ) ≠ 0 := by
  obtain ⟨c,hc,h⟩ := Conjectures.Goldbach.FrontierNoSiegelZero
  let κ := min (c/4) (1/2)
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκc : κ ≤ c/4 := min_le_left _ _
  refine ⟨κ,hκ,(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro P hP q _ hq χ hχ β hβ hβ'
  have hlog : 0 < Real.log P := Real.log_pos (by linarith)
  have hqlog : 0 < Real.log ((q:ℝ)+2) := Real.log_pos (by linarith [(Nat.cast_nonneg (α:=ℝ) q)])
  have hle : Real.log ((q:ℝ)+2) ≤ 2*Real.log P := by
    calc
      _ ≤ Real.log (P^2) := Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (P-2)])
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlt : κ/Real.log P < c/Real.log ((q:ℝ)+2) := by
    apply (div_lt_div_iff₀ hlog hqlog).mpr
    calc
      _ ≤ κ*(2*Real.log P) := mul_le_mul_of_nonneg_left hle hκ.le
      _ < _ := by nlinarith [mul_pos (by linarith : 0 < c-2*κ) hlog]
  exact h q χ β hχ (by linarith) hβ'

def convolution (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n, f t.1 * g t.2

private theorem convolution_comm (f g : ℕ → ℝ) (n : ℕ) :
    convolution f g n = convolution g f n := by
  simpa only [convolution, Prod.swap, mul_comm] using
    (Finset.Nat.sum_antidiagonal_swap (n := n) (f := fun t => g t.1 * f t.2))

def Cube (d : ℕ) (r : ZMod d) : Prop := ∃ u : ℕ, ((u ^ 3 : ℕ) : ZMod d) = r

/-- Residues of one summand for which all four linear forms avoid the local prime. -/
def unitClasses (d : ℕ) [NeZero d] (r : ZMod d) : Finset (ZMod d) :=
  Finset.univ.filter fun x => x != 0 && x + 2 != 0 && r - x != 0 && r - x + 2 != 0

def cubicUnitClasses (d : ℕ) [NeZero d] (r : ZMod d) : Finset (ZMod d) :=
  (unitClasses d r).filter fun x => x ∈ Finset.univ.image (fun t : ZMod d => t ^ 3)

theorem mem_cubicUnitClasses {d : ℕ} [NeZero d] {r x : ZMod d} :
    x ∈ cubicUnitClasses d r ↔ x ∈ unitClasses d r ∧ Cube d x := by
  rw [cubicUnitClasses, Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h
    exact ⟨t.val, by simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using ht⟩
  · rintro ⟨t, ht⟩
    exact Finset.mem_image.mpr ⟨(t : ZMod d), Finset.mem_univ _, by simpa using ht⟩

/-- The two coordinates of a left summand are its class modulo seven and its
partner's class modulo thirteen. Together they determine its class modulo ninety-one. -/
def localCoordinates (n : ℕ) : ZMod 91 ≃ ZMod 7 × ZMod 13 :=
  (ZMod.chineseRemainder (show Nat.Coprime 7 13 by decide)).toEquiv.trans
    ((Equiv.refl (ZMod 7)).prodCongr (Equiv.subLeft (n : ZMod 13)))

def pairedResidues (n : ℕ) (A : Finset (ZMod 7)) (B : Finset (ZMod 13)) : Finset (ZMod 91) :=
  (A ×ˢ B).map (localCoordinates n).symm.toEmbedding

theorem mem_pairedResidues {n : ℕ} {A : Finset (ZMod 7)} {B : Finset (ZMod 13)} {x : ZMod 91} :
    x ∈ pairedResidues n A B ↔ (localCoordinates n x).1 ∈ A ∧ (localCoordinates n x).2 ∈ B := by
  simp only [pairedResidues, Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_product]

def unitResidues (n : ℕ) := pairedResidues n (unitClasses 7 n) (unitClasses 13 n)
def cubicResidues (n : ℕ) := pairedResidues n (cubicUnitClasses 7 n) (cubicUnitClasses 13 n)

private theorem localCoordinates_sum (p q : ℕ) :
    localCoordinates (p + q) (p : ZMod 91) = ((p : ZMod 7), (q : ZMod 13)) := by
  simp [localCoordinates, Prod.map, Equiv.subLeft_apply]

private theorem mem_unitClasses_sum (d : ℕ) [Fact d.Prime] (p q : ℕ) :
    (p : ZMod d) ∈ unitClasses d (p + q) ↔ (p * (p + 2) * q * (q + 2)).Coprime d := by
  rw [← ZMod.isUnit_iff_coprime, isUnit_iff_ne_zero]
  simp [unitClasses, and_assoc]

theorem mem_unitResidues_sum (p q : ℕ) :
    (p : ZMod 91) ∈ unitResidues (p + q) ↔ (p * (p + 2) * q * (q + 2)).Coprime 91 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [unitResidues, mem_pairedResidues, localCoordinates_sum]
  simp only [Nat.cast_add]
  change (p : ZMod 7) ∈ unitClasses 7 (p + q) ∧ (q : ZMod 13) ∈ unitClasses 13 (p + q) ↔
    (p * (p + 2) * q * (q + 2)).Coprime (7 * 13)
  rw [mem_unitClasses_sum, add_comm (p : ZMod 13) q, mem_unitClasses_sum,
    Nat.coprime_mul_iff_right]
  rw [show q * (q + 2) * p * (p + 2) = p * (p + 2) * q * (q + 2) by ring]

theorem mem_cubicResidues_sum (p q : ℕ) :
    (p : ZMod 91) ∈ cubicResidues (p + q) ↔
    (p * (p + 2) * q * (q + 2)).Coprime 91 ∧
      (∃ u : ℕ, Nat.mod (u ^ 3) 7 = Nat.mod p 7) ∧
      (∃ v : ℕ, Nat.mod (v ^ 3) 13 = Nat.mod q 13) := by
  rw [← mem_unitResidues_sum, cubicResidues, unitResidues, mem_pairedResidues,
    mem_pairedResidues, localCoordinates_sum, mem_cubicUnitClasses, mem_cubicUnitClasses]
  simp only [Cube, ZMod.natCast_eq_natCast_iff']
  tauto

private theorem density_seven : ∀ r : ZMod 7, r ≠ 6 →
    1 ≤ (cubicUnitClasses 7 r).card ∧ (unitClasses 7 r).card ≤ 3 * (cubicUnitClasses 7 r).card := by
  decide

private theorem density_thirteen : ∀ r : ZMod 13,
    2 ≤ (cubicUnitClasses 13 r).card ∧
    2 * (unitClasses 13 r).card ≤ 9 * (cubicUnitClasses 13 r).card := by
  decide

theorem local_density (n : ℕ) (h6 : Nat.mod n 6 = 4) (hc : Compatible n) :
    2 ≤ (cubicResidues n).card ∧ 2 * (unitResidues n).card ≤ 27 * (cubicResidues n).card := by
  have hclass := (Conjectures.Cuts.Task200cb2ac309d434301f1b1c2 n).mp ⟨h6, hc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hclass
  have h7 : (n : ZMod 7) ≠ 6 := by
    intro he
    have := (ZMod.natCast_eq_natCast_iff' n 6 7).mp he
    omega
  obtain ⟨h7pos, h7ratio⟩ := density_seven n h7
  obtain ⟨h13pos, h13ratio⟩ := density_thirteen n
  simp only [cubicResidues, unitResidues, pairedResidues, Finset.card_map, Finset.card_product]
  refine ⟨Nat.mul_le_mul h7pos h13pos, ?_⟩
  calc
    _ = (unitClasses 7 n).card * (2 * (unitClasses 13 n).card) := by ring
    _ ≤ (3 * (cubicUnitClasses 7 n).card) * (9 * (cubicUnitClasses 13 n).card) :=
      Nat.mul_le_mul h7ratio h13ratio
    _ = _ := by ring

theorem local_density_sharp {n : ℕ} (hn : Nat.mod n 91 = 64) :
    (cubicResidues n).card = 2 ∧ (unitResidues n).card = 27 := by
  have h91 : Nat.ModEq 91 n 64 := hn
  have h7 : (n : ZMod 7) = 1 :=
    ((ZMod.natCast_eq_natCast_iff n 64 7).mpr (h91.of_dvd (by decide))).trans (by decide)
  have h13 : (n : ZMod 13) = 12 :=
    ((ZMod.natCast_eq_natCast_iff n 64 13).mpr (h91.of_dvd (by decide))).trans (by decide)
  simp only [cubicResidues, unitResidues, pairedResidues, Finset.card_map, Finset.card_product, h7, h13]
  decide

/-- One complete period after imposing any further conditions of period coprime to 91. -/
def sieveResidues {d : ℕ} (hd : Nat.Coprime 91 d) (A : Finset (ZMod 91))
    (S : Finset (ZMod d)) : Finset (ZMod (91 * d)) :=
  (A ×ˢ S).map (ZMod.chineseRemainder hd).symm.toEquiv.toEmbedding

theorem local_density_after_sieving {n d : ℕ} (hd : Nat.Coprime 91 d)
    (h6 : Nat.mod n 6 = 4) (hc : Compatible n) (S : Finset (ZMod d)) :
    2 * S.card ≤ (sieveResidues hd (cubicResidues n) S).card ∧
    2 * (sieveResidues hd (unitResidues n) S).card ≤
      27 * (sieveResidues hd (cubicResidues n) S).card := by
  obtain ⟨hpos, hratio⟩ := local_density n h6 hc
  simp only [sieveResidues, Finset.card_map, Finset.card_product, ← Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul_right _ hpos, Nat.mul_le_mul_right _ hratio⟩


private theorem cube_iff (d n : ℕ) :
    Cube d n ↔ ∃ u : ℕ, Nat.mod (u ^ 3) d = Nat.mod n d :=
  exists_congr fun u => ZMod.natCast_eq_natCast_iff' (u ^ 3) n d

def restrictCubes (d : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if Cube d k then f k else 0

private def reflected (d : ℕ) (r : ZMod d) (h : ℕ → ℝ) (k : ℕ) : ℝ :=
  if Cube d (r - k) then h k else 0

private theorem convolution_reflect (d n : ℕ) (f h : ℕ → ℝ) :
    convolution (restrictCubes d f) h n = convolution f (reflected d n h) n := by
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ hpq
  have hadd : (p : ZMod d) + q = n := by
    simpa only [Nat.cast_add] using congrArg (fun x : ℕ => (x : ZMod d))
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hpq : p + q = n)
  have heq : (n : ZMod d) - q = p := sub_eq_iff_eq_add.mpr hadd.symm
  by_cases hc : Cube d p <;> simp [restrictCubes, reflected, heq, hc]

def Majorized (h G : ℕ → ℝ) : Prop := ∀ k, 0 ≤ h k ∧ h k ≤ G k

private theorem restrict_majorized {h G : ℕ → ℝ} (hh : Majorized h G) (d : ℕ) :
    Majorized (restrictCubes d h) G := by
  intro k
  by_cases hc : Cube d k
  · simpa [restrictCubes, hc] using hh k
  · simpa [restrictCubes, hc] using (hh k).1.trans (hh k).2

/-- One-sided convolution comparison against all functions bounded by the sieve majorant. -/
def SieveComparison (D : Finset ℕ) (B : ℕ) (w m G err : ℕ → ℝ) : Prop :=
  ∀ h : ℕ → ℝ, Majorized h G → ∃ E : Finset ℕ, E.card ≤ B ∧
    ∀ n ∈ D, n ∉ E → convolution m h n ≤ convolution w h n + err n

/-- On each target residue class the restriction on the first summand is a fixed test
on the second. Taking the union of the exceptional sets costs one factor of the modulus. -/
theorem restrict_comparison {D : Finset ℕ} {B : ℕ} {w m G err : ℕ → ℝ}
    (hc : SieveComparison D B w m G err) (d : ℕ) [NeZero d] :
    SieveComparison D (d * B) (restrictCubes d w) (restrictCubes d m) G err := by
  intro h hh
  have htest (r : ZMod d) : Majorized (reflected d r h) G := by
    intro k
    by_cases hcube : Cube d (r - k)
    · simpa [reflected, hcube] using hh k
    · simpa [reflected, hcube] using (hh k).1.trans (hh k).2
  choose E hsize hbound using fun r : ZMod d => hc (reflected d r h) (htest r)
  refine ⟨Finset.univ.biUnion E, ?_, ?_⟩
  · simpa only [Finset.card_univ, ZMod.card] using
      Finset.card_biUnion_le_card_mul Finset.univ E B (fun r _ => hsize r)
  · intro n hn hout
    have he : n ∉ E (n : ZMod d) := fun hmem =>
      hout (Finset.mem_biUnion.mpr ⟨(n : ZMod d), Finset.mem_univ _, hmem⟩)
    simpa only [convolution_reflect] using hbound (n : ZMod d) n hn he

private theorem represented_of_positive {w : ℕ → ℝ} {n : ℕ}
    (hs : ∀ p, w p ≠ 0 → Chen p)
    (hp : 0 < convolution (restrictCubes 7 w) (restrictCubes 13 w) n) : Represented n := by
  by_contra hn
  have hz : convolution (restrictCubes 7 w) (restrictCubes 13 w) n = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨p, q⟩ hpq
    by_cases hl : Cube 7 p
    · by_cases hr : Cube 13 q
      · by_cases hwp : w p = 0
        · simp [restrictCubes, hwp]
        by_cases hwq : w q = 0
        · simp [restrictCubes, hwq]
        exact (hn ⟨p, q, hs p hwp, hs q hwq, Finset.HasAntidiagonal.mem_antidiagonal.mp hpq,
          (cube_iff 7 p).mp hl, (cube_iff 13 q).mp hr⟩).elim
      · simp [restrictCubes, hr]
    · simp [restrictCubes, hl]
  exact (ne_of_gt hp) hz

/-- Analytic inputs on one block. The model may itself fail on an exceptional set. -/
def BlockEstimate (D : Finset ℕ) (B : ℕ) : Prop :=
  ∃ (w m G err : ℕ → ℝ) (E : Finset ℕ),
    (∀ p, w p ≠ 0 → Chen p) ∧ Majorized w G ∧ Majorized m G ∧
    SieveComparison (D.filter (fun n => Nat.mod n 6 = 4 ∧ Compatible n)) B w m G err ∧ E.card ≤ B ∧
    ∀ n ∈ D, Nat.mod n 6 = 4 → Compatible n → n ∉ E →
      2 * err n < convolution (restrictCubes 7 m) (restrictCubes 13 m) n

theorem exception_card_le {D : Finset ℕ} {B : ℕ} (hb : BlockEstimate D B) :
    (D.filter (fun n => Nat.mod n 6 = 4 ∧ Compatible n ∧ ¬ Represented n)).card ≤ 21 * B := by
  obtain ⟨w, m, G, err, E, hs, hw, hm, hc, hE, hlower⟩ := hb
  obtain ⟨L, hL, hleft⟩ := restrict_comparison hc 7 (restrictCubes 13 w) (restrict_majorized hw 13)
  obtain ⟨R, hR, hright⟩ := restrict_comparison hc 13 (restrictCubes 7 m) (restrict_majorized hm 7)
  have cover : D.filter (fun n => Nat.mod n 6 = 4 ∧ Compatible n ∧ ¬ Represented n) ⊆ L ∪ R ∪ E := by
    intro n hn
    obtain ⟨hnD, h6, hloc, hbad⟩ := Finset.mem_filter.mp hn
    by_contra hout
    simp only [Finset.mem_union, not_or] at hout
    have hadm : n ∈ D.filter (fun k => Nat.mod k 6 = 4 ∧ Compatible k) :=
      Finset.mem_filter.mpr ⟨hnD, h6, hloc⟩
    have h₁ := hleft n hadm hout.1.1
    have h₂ := hright n hadm hout.1.2
    rw [convolution_comm (restrictCubes 13 m), convolution_comm (restrictCubes 13 w)] at h₂
    exact hbad (represented_of_positive hs (by linarith [hlower n hnD h6 hloc hout.2]))
  calc
    _ ≤ (L ∪ R ∪ E).card := Finset.card_le_card cover
    _ ≤ (L ∪ R).card + E.card := Finset.card_union_le _ _
    _ ≤ L.card + R.card + E.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 21 * B := by omega


/-- A power saving for the sieve comparison and the model gives the same exponent for the
frozen statement. Both analytic estimates are explicit inputs to this reduction. -/
theorem of_block_estimates {δ C : ℝ} {T : ℕ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hC : 0 < C)
    (h : ∀ X : ℕ, T ≤ X → ∃ B : ℕ,
      (B : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) ∧ BlockEstimate (Finset.Icc X (2 * X)) B) :
    (by
  classical
  exact let ch := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length≤2; ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc X (2*X)).filter (fun n : ℕ => Nat.mod n 6=4 ∧ (∃ a b : ℕ, a<91 ∧ b<91 ∧ (a*(a+2)*b*(b+2)).Coprime 91 ∧ Nat.mod (a+b) 91=Nat.mod n 91 ∧ (∃ u : ℕ, Nat.mod (u^3) 7=Nat.mod a 7) ∧ (∃ v : ℕ, Nat.mod (v^3) 13=Nat.mod b 13)) ∧ ¬ (∃ p q : ℕ, ch p ∧ ch q ∧ p+q=n ∧ (∃ u : ℕ, Nat.mod (u^3) 7=Nat.mod p 7) ∧ (∃ v : ℕ, Nat.mod (v^3) 13=Nat.mod q 13)))).card:ℝ)≤C*(X:ℝ)^(1-δ)) := by
  refine ⟨δ, 21 * C, hδ, hδ₁, by positivity, T, ?_⟩
  intro X hX
  obtain ⟨B, hB, hb⟩ := h X hX
  have hcard : (((Finset.Icc X (2 * X)).filter
      (fun n => Nat.mod n 6 = 4 ∧ Compatible n ∧ ¬ Represented n)).card : ℝ) ≤ 21 * (B : ℝ) := by
    exact_mod_cast exception_card_le hb
  exact hcard.trans (by linarith only [hB] : 21 * (B : ℝ) ≤ (21 * C) * (X : ℝ) ^ (1 - δ))

namespace RoughModel

open Finset
open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley

private def fourRoots (n d : ℕ) : Finset (ZMod d) := {0, -2, (n : ZMod d), (n : ZMod d) + 2}

/-- Bad left-summand residues for the four linear forms, including both cube restrictions. -/
def bad (n d : ℕ) : Finset (ZMod d) :=
  if h : d = 7 then h.symm ▸ (cubicUnitClasses 7 n)ᶜ
  else if h : d = 13 then h.symm ▸ ((cubicUnitClasses 13 n).map
    (Equiv.subLeft (n : ZMod 13)).toEmbedding)ᶜ
  else fourRoots n d

def density (n p : ℕ) : ℝ := ((bad n p).card : ℝ) / p

private theorem fourRoots_card (n d : ℕ) : (fourRoots n d).card ≤ 4 := by
  unfold fourRoots
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_le_two 1)) 1)

private theorem weight_bounds {n p : ℕ} (hp : p.Prime) (h6 : Nat.mod n 6 = 4)
    (hc : Compatible n) :
    0 ≤ density n p ∧ density n p ≤ 12 / 13 ∧ density n p ≤ 13 / (p : ℝ) := by
  have hn7 : (n : ZMod 7) ≠ 6 := by
    have h := (Conjectures.Cuts.Task200cb2ac309d434301f1b1c2 n).mp ⟨h6, hc⟩
    simp only [mem_insert, mem_singleton] at h
    intro he
    have := (ZMod.natCast_eq_natCast_iff' n 6 7).mp he
    omega
  have hmod6 : Nat.ModEq 6 n 4 := h6
  have hcard : (bad n p).card < p ∧ (bad n p).card ≤ 13 := by
    by_cases h7 : p = 7
    · subst p
      have hs := (density_seven n hn7).1
      simp only [bad, dite_eq_left, card_compl, ZMod.card]
      omega
    by_cases h13 : p = 13
    · subst p
      have hs := (density_thirteen n).1
      simp only [bad, dite_eq_right (by decide : (13:ℕ) ≠ 7), dite_eq_left, card_compl, card_map, ZMod.card]
      omega
    rw [bad, dite_eq_right h7, dite_eq_right h13]
    have h4 := fourRoots_card n p
    refine ⟨?_, by omega⟩
    by_cases hp4 : 4 < p
    · omega
    have hor : p = 2 ∨ p = 3 := by
      have := hp.two_le
      interval_cases p <;> norm_num at *
    rcases hor with rfl | rfl
    · have he : (n : ZMod 2) = 0 := ((ZMod.natCast_eq_natCast_iff n 4 2).mpr (hmod6.of_dvd (by decide))).trans (by decide)
      unfold fourRoots
      rw [he]
      decide
    · have he : (n : ZMod 3) = 1 := ((ZMod.natCast_eq_natCast_iff n 4 3).mpr (hmod6.of_dvd (by decide))).trans (by decide)
      unfold fourRoots
      rw [he]
      decide
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold density
  refine ⟨by positivity, ?_, div_le_div_of_nonneg_right (by exact_mod_cast hcard.2) hpos.le⟩
  rw [div_le_div_iff₀ hpos (by norm_num)]
  have hk : (bad n p).card + 1 ≤ p := hcard.1
  by_cases hp13 : p ≤ 13
  · exact_mod_cast (by omega : (bad n p).card * 13 ≤ 12 * p)
  · by_cases h : p = 7 ∨ p = 13
    · omega
    have h4 : (bad n p).card ≤ 4 := by
      simpa only [bad, dite_eq_right (not_or.mp h).1, dite_eq_right (not_or.mp h).2] using fourRoots_card n p
    exact_mod_cast (by omega : (bad n p).card * 13 ≤ 12 * p)

private theorem simultaneous_classes (A : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    ∃ R : Finset (ZMod (∏ p ∈ s, p)),
      R.card = ∏ p ∈ s, (A p).card ∧
      ∀ k : ℕ, (k : ZMod (∏ p ∈ s, p)) ∈ R ↔ ∀ p ∈ s, (k : ZMod p) ∈ A p := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, notMem_empty, false_implies, forall_const, iff_true]
    exact ⟨univ, by simp, fun _ => mem_univ _⟩
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    obtain ⟨R, hR, hmem⟩ := ih (fun q hq => hs q (mem_insert_of_mem hq))
    let d := ∏ q ∈ s, q
    have cop : p.Coprime d := Nat.coprime_prod_right_iff.mpr
      (fun q hq => (Nat.coprime_primes hp (hs q (mem_insert_of_mem hq))).mpr
        (fun he => hps (he ▸ hq)))
    rw [prod_insert (f := fun q : ℕ => q) hps, prod_insert (f := fun q => (A q).card) hps]
    let e := ZMod.chineseRemainder cop
    refine ⟨((A p ×ˢ R).map e.symm.toEquiv.toEmbedding), by simp [hR], ?_⟩
    intro k
    rw [mem_map_equiv]
    change e (k : ZMod (p*d)) ∈ A p ×ˢ R ↔ _
    rw [map_natCast, mem_product, forall_mem_insert]
    exact and_congr_right (fun _ => hmem k)

private theorem interval_discrepancy (a b d : ℕ) (hab : a ≤ b) (hd : 0 < d) (R : Finset (ZMod d)) :
    |(((Icc a b).filter (fun x : ℕ => (x : ZMod d) ∈ R)).card : ℝ) -
      ((b-a+1 : ℕ) : ℝ) * R.card / d| ≤ R.card := by
  let : NeZero d := ⟨hd.ne'⟩
  let C := fun r : ZMod d => (((Icc a b).filter (fun x : ℕ => (x : ZMod d) = r)).card : ℝ)
  let L : ℝ := (b-a+1 : ℕ)
  have h (r : ZMod d) : |C r - L / d| ≤ 1 := by
    have he (x : ℕ) : (x : ZMod d) = r ↔ Nat.ModEq d x r.val := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    simpa only [C, L, he] using
      Conjectures.Goldbach.FareyFullSieveRemainder_aux.card_modEq_Icc d r.val a b hd hab
  have hsum := sum_card_fiberwise_eq_card_filter (Icc a b) R (fun x : ℕ => (x : ZMod d))
  rw [← hsum, Nat.cast_sum]
  change |(∑ r ∈ R, C r) - L * R.card / d| ≤ R.card
  rw [show L * R.card / d = ∑ _r ∈ R, L / d by simp; ring, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun r _ => h r)).trans_eq (by simp))

private theorem intersection_discrepancy (a b n : ℕ) (hab : a ≤ b) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    |intersectionCount (Icc a b) (fun p x : ℕ => (x : ZMod p) ∈ bad n p) s -
      ((b-a+1 : ℕ) : ℝ) * ∏ p ∈ s, density n p| ≤ ((∏ p ∈ s, p : ℕ) : ℝ) := by
  let d := ∏ p ∈ s, p
  have hd : 0 < d := prod_pos fun p h => (hs p h).pos
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨R, hR, hm⟩ := simultaneous_classes (bad n) s hs
  have bound := interval_discrepancy a b d hab hd R
  have hcap : R.card ≤ d := (card_le_univ R).trans_eq (ZMod.card d)
  have hw : (∏ p ∈ s, density n p) = (R.card : ℝ) / d := by
    simp only [density, prod_div_distrib, hR, d, Nat.cast_prod]
  rw [hw, ← mul_div_assoc]
  simpa only [intersectionCount, hm, d] using bound.trans (by exact_mod_cast hcap : (R.card : ℝ) ≤ d)

private theorem gap_exp {x : ℝ} (_hx : 0 ≤ x) (hx' : x ≤ 12 / 13) :
    -x - 13 * x ^ 2 ≤ Real.log (1-x) := by
  have ht : 0 < 1-x := by linarith
  have hle : (1-x)⁻¹ ≤ 13 := (inv_le_comm₀ ht (by norm_num : (0:ℝ) < 13)).mpr (by linarith)
  have he := inv_mul_cancel₀ ht.ne'
  have hsq := mul_le_mul_of_nonneg_right hle (sq_nonneg x)
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos ht)
  nlinarith [congrArg (fun t : ℝ => t * x) he]

private theorem block_controls (n z : ℕ) (h6 : Nat.mod n 6 = 4) (hc : Compatible n)
    (hz : 2 ≤ z) (j : ℕ) :
    (∑ p ∈ FareyBrun.blocks 1 z j, density n p) ≤ 52 ∧
    Real.exp (-676) ≤ ∏ p ∈ FareyBrun.blocks 1 z j, (1-density n p) := by
  let P := FareyBrun.blocks 1 z j
  have hw (p : ℕ) (hp : p ∈ P) := weight_bounds (FareyBrun.blocks_prime 1 z j p hp) h6 hc
  have hsum : (∑ p ∈ P, density n p) ≤ 52 := calc
    _ ≤ ∑ p ∈ P, (13/2 : ℝ) * (2/(p:ℝ)) := sum_le_sum (fun p hp =>
      (hw p hp).2.2.trans_eq (by ring))
    _ = (13/2 : ℝ) * ∑ p ∈ P, 2/(p:ℝ) := (mul_sum ..).symm
    _ ≤ 52 := by linarith [FareyBrun.block_mass 1 z j hz]
  refine ⟨hsum, ?_⟩
  have hlog (p : ℕ) (hp : p ∈ P) : -13*density n p ≤ Real.log (1-density n p) := by
    have t := hw p hp
    have h := gap_exp t.1 t.2.1
    nlinarith [mul_nonneg t.1 (sub_nonneg.mpr t.2.1)]
  calc
    Real.exp (-676) ≤ Real.exp (∑ p ∈ P, -13*density n p) := by
      rw [← mul_sum]
      apply Real.exp_le_exp.mpr
      linarith
    _ ≤ Real.exp (∑ p ∈ P, Real.log (1-density n p)) :=
      Real.exp_le_exp.mpr (sum_le_sum hlog)
    _ = _ := by rw [Real.exp_sum]; exact prod_congr rfl (fun p hp => Real.exp_log (by linarith [(hw p hp).2.1]))

private theorem exists_rank : ∃ K : ℕ, ∀ {m : ℕ} (S V : Fin m → ℝ),
    (∀ j, 0 ≤ S j ∧ S j ≤ 52) → (∀ j, Real.exp (-676) ≤ V j) →
    (∑ j, (S j ^ (2 * FareyBrun.rank K j.val + 1) /
      ((2 * FareyBrun.rank K j.val + 1).factorial : ℝ)) / V j) ≤ 1/8 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * Real.exp 104 / Real.exp (-676))
  have htwo : (8 * Real.exp 104 / Real.exp (-676)) ≤ (2:ℝ)^K :=
    hK.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=K)).le)
  refine ⟨K, ?_⟩
  intro m S V hS hV
  let k := fun j : Fin m => 2 * FareyBrun.rank K j.val + 1
  let t := fun i : ℕ => (104:ℝ)^i / (i.factorial : ℝ)
  have hdiv (j : Fin m) : 8 * Real.exp 104 ≤ 2^(k j) * V j := by
    have hidx : K ≤ k j := by dsimp [k, FareyBrun.rank]; omega
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hidx
    exact ((div_le_iff₀ (Real.exp_pos _)).mp htwo).trans
      (mul_le_mul hpow (hV j) (Real.exp_pos _).le (by positivity))
  have hterm (j : Fin m) : (S j ^ k j / ((k j).factorial : ℝ)) / V j ≤ t (k j) / (8 * Real.exp 104) := by
    have hv := (Real.exp_pos _).trans_le (hV j)
    have hfac : (0:ℝ) < (k j).factorial := by positivity
    dsimp [t]
    rw [div_div, div_div, div_le_div_iff₀ (mul_pos hfac hv) (by positivity)]
    have hh := mul_le_mul (pow_le_pow_left₀ (hS j).1 (hS j).2 (k j)) (hdiv j)
      (by positivity : 0 ≤ 8 * Real.exp 104) (by positivity)
    calc
      _ = (S j ^ k j * (8 * Real.exp 104)) * ((k j).factorial : ℝ) := by ring
      _ ≤ (52 ^ k j * (2 ^ k j * V j)) * ((k j).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hh hfac.le
      _ = _ := by rw [show (104:ℝ) = 52*2 by norm_num, mul_pow]; ring
  have hinj : Function.Injective k := by
    intro i j hh
    apply Fin.ext
    dsimp [k, FareyBrun.rank] at hh
    omega
  have hsum : ∑ j : Fin m, t (k j) ≤ Real.exp 104 := by
    rw [← sum_image (f := t) (g := k) (hinj.injOn)]
    have hsub : univ.image k ⊆ range (2*(K+m+2)+1) := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := mem_image.mp ha
      apply mem_range.mpr
      dsimp [k, FareyBrun.rank]
      omega
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by dsimp [t]; positivity)).trans
      (Real.sum_le_exp_of_nonneg (by norm_num) _)
  apply (sum_le_sum (fun j _ => hterm j)).trans
  rw [← sum_div]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

def localProduct (n z : ℕ) : ℝ := ∏ p ∈ FareyBrun.primes z, (1 - density n p)

def roughCount (a b n z : ℕ) : ℕ :=
  ((Icc a b).filter fun x : ℕ => ∀ p ∈ FareyBrun.primes z, (x : ZMod p) ∉ bad n p).card

private theorem window_lower : ∃ K : ℕ, ∀ n z a b : ℕ, Nat.mod n 6 = 4 → Compatible n →
    2 ≤ z → a ≤ b →
    ((b-a+1 : ℕ):ℝ) * localProduct n z / 2 -
      (1+2*(FareyBrun.blockCount z:ℝ)) * ((z^(8*(K+2)) : ℕ):ℝ)^2 ≤ roughCount a b n z := by
  obtain ⟨K, hK⟩ := exists_rank
  refine ⟨K, ?_⟩
  intro n z a b h6 hc hz hab
  let m := FareyBrun.blockCount z
  let P := fun j : Fin m => FareyBrun.blocks 1 z j.val
  let r := fun j : Fin m => FareyBrun.rank K j.val
  let W := z ^ (8*(K+2))
  have hp (j : Fin m) (p : ℕ) (h : p ∈ P j) := FareyBrun.blocks_prime 1 z j.val p h
  have hd : Pairwise (fun i j => Disjoint (P i) (P j)) := FareyBrun.block_disjoint 1 z hz
  have hgood : FareyBrun.good 1 z = FareyBrun.primes z := by
    apply filter_true_of_mem
    intro p hp
    exact fun h => (mem_filter.mp hp).2.ne_one (Nat.dvd_one.mp h)
  have hcov : univ.biUnion P = FareyBrun.primes z := (FareyBrun.block_cover 1 z hz).trans hgood
  have htail := hK (fun j : Fin m => ∑ p ∈ P j, density n p)
    (fun j => ∏ p ∈ P j, (1 - density n p))
    (fun j => ⟨sum_nonneg (fun p h => (weight_bounds (hp j p h) h6 hc).1),
      (block_controls n z h6 hc hz j.val).1⟩) (fun j => (block_controls n z h6 hc hz j.val).2)
  have hweight (j : Fin m) (p : ℕ) (h : p ∈ P j) :
      0 ≤ density n p ∧ density n p < 1 :=
    ⟨(weight_bounds (hp j p h) h6 hc).1, lt_of_le_of_lt (weight_bounds (hp j p h) h6 hc).2.1 (by norm_num)⟩
  have hround (k : Fin m → ℕ) (hk : ∀ j, k j ≤ 2*r j+1) :
      ∃ E : ℝ, (choices P k).card * E ≤ (W:ℝ)^2 ∧ ∀ f ∈ choices P k,
      |intersectionCount (Icc a b) (fun p x : ℕ => (x : ZMod p) ∈ bad n p) (selected f) -
       ((b-a+1 : ℕ):ℝ) * ∏ j, ∏ p ∈ f j, density n p| ≤ E := by
    have hs (f : Fin m → Finset ℕ) (hf : f ∈ choices P k) : selectedProduct f ≤ W := by
      have hr := FareyBrun.rank_support K P hd (show (1:ℝ) ≤ z by exact_mod_cast (by omega : 1 ≤ z))
        (fun j p h => (mem_filter.mp h).2.2) k hk hf
      exact_mod_cast hr
    refine ⟨W, ?_, ?_⟩
    · have hcard : ((choices P k).card : ℝ) ≤ W := by exact_mod_cast choices_card_le_of_product_le P hp hd k W hs
      simpa [sq] using mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (α:=ℝ) W)
    · intro f hf
      have hw : (∏ p ∈ selected f, density n p) = ∏ j, ∏ p ∈ f j, density n p := by
        apply prod_biUnion
        intro j _ i _ hji
        exact (hd hji).mono (mem_choices.mp hf j).1 (mem_choices.mp hf i).1
      rw [← hw]
      exact (intersection_discrepancy a b n hab (selected f) (selected_primes hp hf)).trans (by exact_mod_cast hs f hf)
  have h := FareyBrun.finite_block_lower (Icc a b) P (fun p x : ℕ => (x:ZMod p) ∈ bad n p)
    r (density n) ((b-a+1 : ℕ):ℝ) ((W:ℝ)^2) (1/8) (by positivity) hweight htail hround
  have hprod : (∏ j, ∏ p ∈ P j, (1-density n p)) = localProduct n z := by
    unfold localProduct
    rw [← hcov, prod_biUnion (hd.set_pairwise _)]
  have hset (x : ℕ) : (∀ j p, p ∈ P j → (x:ZMod p) ∉ bad n p) ↔ ∀ p ∈ FareyBrun.primes z, (x:ZMod p) ∉ bad n p := by
    rw [←hcov]
    simp only [mem_biUnion, mem_univ, true_and]
    aesop
  simp only [hprod, hset, Fintype.card_fin] at h
  have hV : 0 ≤ localProduct n z := prod_nonneg (fun p h => by
    have ht := (weight_bounds (mem_filter.mp h).2 h6 hc).2.1
    linarith)
  have hExp : Real.exp (1/8) ≤ 3 := (Real.exp_le_exp.mpr (by norm_num : (1/8:ℝ) ≤ 1)).trans
    (le_of_lt (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3))
  apply le_trans _ h
  dsimp only [m,W]
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (b-a+1)) hV) (sub_nonneg.mpr hExp)]

def primeSurvival (z : ℕ) : ℝ := ∏ p ∈ FareyBrun.primes z, (1 - (p:ℝ)⁻¹)

private theorem survival_pos (z : ℕ) : 0 < primeSurvival z := by
  apply prod_pos
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)

private def eulerConstant : ℝ := Real.exp (-2400 * ∑' k : ℕ, ((k:ℝ)^2)⁻¹)

private theorem prime_factor_lower {n p : ℕ} (hp : p.Prime) (h6 : Nat.mod n 6 = 4)
    (hc : Compatible n) :
    Real.exp (-2400 * ((p:ℝ)^2)⁻¹) * (1-(p:ℝ)⁻¹)^4 ≤ 1 - density n p := by
  let x := (p:ℝ)⁻¹
  let w := density n p
  have hpos : 0 < x := inv_pos.mpr (by exact_mod_cast hp.pos)
  have hx1 : 0 < 1-x := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  obtain ⟨hw0, hw1, hw13⟩ := weight_bounds hp h6 hc
  have hwp : w ≤ 13*x := by simpa [w,x,div_eq_mul_inv] using hw13
  have hw : w ≤ 4*x+169*x^2 := by
    by_cases h : p = 7 ∨ p = 13
    · rcases h with rfl|rfl <;> dsimp [x,w] <;> norm_num at * <;> linarith
    · have h4 : (bad n p).card ≤ 4 := by
        simpa only [bad, dite_eq_right (not_or.mp h).1, dite_eq_right (not_or.mp h).2] using fourRoots_card n p
      have hh : w ≤ 4*x := by
        dsimp [w,x,density]
        rw [div_eq_mul_inv]
        gcongr
        exact_mod_cast h4
      linarith [sq_nonneg x]
  have hsq : w^2 ≤ (13*x)^2 := pow_le_pow_left₀ hw0 hwp 2
  have hlog : -2400*x^2 + 4*Real.log (1-x) ≤ Real.log (1-w) := by
    have h1 := gap_exp hw0 hw1
    change -w - 13*w^2 ≤ _ at h1
    nlinarith [Real.log_le_sub_one_of_pos hx1, sq_nonneg x]
  have hE := Real.exp_le_exp.mpr hlog
  rw [Real.exp_add, Real.exp_log (by linarith : 0 < 1-w)] at hE
  have h4exp : Real.exp (4*Real.log (1-x)) = (1-x)^4 := by
    rw [show (4:ℝ) = (4:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hx1]
  rw [h4exp] at hE
  simpa only [x,w,inv_pow] using hE

private theorem euler_lower {n : ℕ} (h6 : Nat.mod n 6 = 4) (hc : Compatible n) (z : ℕ) :
    eulerConstant * (primeSurvival z)^4 ≤ localProduct n z := by
  let P := FareyBrun.primes z
  have hs := (Real.summable_nat_pow_inv.mpr (by decide : 1<2)).sum_le_tsum P (fun _ _ => by positivity)
  have he : eulerConstant ≤ ∏ p ∈ P, Real.exp (-2400 * ((p:ℝ)^2)⁻¹) := by
    rw [← Real.exp_sum, ← mul_sum]
    apply Real.exp_le_exp.mpr
    linarith
  apply le_trans (mul_le_mul_of_nonneg_right he (by positivity))
  unfold primeSurvival localProduct
  rw [← prod_pow, ← prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp =>
    prime_factor_lower (mem_filter.mp hp).2 h6 hc

/-- The four-form sieve has the predicted lower order in every sufficiently long interval
at any sufficiently small fixed power cutoff. The lower constant is uniform in the power. -/
theorem power_cutoff_count :
    ∃ U₀ : ℕ, 0 < U₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ U : ℕ, U₀ ≤ U → ∀ᶠ X : ℕ in Filter.atTop,
      13 ≤ FareyBrun.cut X U ∧ ∀ n a b : ℕ, Nat.mod n 6 = 4 → Compatible n →
      a ≤ b → X ≤ 8*(b-a+1) →
      c * ((b-a+1 : ℕ):ℝ) * primeSurvival (FareyBrun.cut X U)^4 ≤
        roughCount a b n (FareyBrun.cut X U) ∧
      ((b-a+1 : ℕ):ℝ) * localProduct n (FareyBrun.cut X U) / 4 ≤
        roughCount a b n (FareyBrun.cut X U) := by
  obtain ⟨K,hK⟩ := window_lower
  obtain ⟨c,hcpos,hc⟩ := FareyBrun.mertens_weak_floor
  let U₀ := 4096 + 1024*K
  have hU₀ : 0 < U₀ := by dsimp [U₀]; omega
  have he : 0 < eulerConstant := Real.exp_pos _
  refine ⟨U₀,hU₀,eulerConstant/4,by positivity,?_⟩
  intro U hUmin
  have hU : 4096 ≤ U := by dsimp only [U₀] at hUmin; omega
  have hU0 : 0 < U := by omega
  have hcut := ((tendsto_rpow_atTop (by positivity : (0:ℝ)<1/(U:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 13
  have hlarge := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (32 / (eulerConstant*c^4))
  filter_upwards [hcut, hlarge, FareyBrun.count_eventually, Filter.eventually_ge_atTop (2:ℕ)]
    with X hz0 hlarge hblock hX
  let z := FareyBrun.cut X U
  have hz : 13 ≤ z := Nat.le_floor hz0
  refine ⟨hz, ?_⟩
  intro n a b h6 hloc hab hlength
  have hzX : z ≤ X := (FareyBrun.cut_le_sqrt X U (by omega) (by omega)).trans (Nat.sqrt_le_self _)
  have hXpos : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hW : ((z^(8*(K+2)):ℕ):ℝ) ≤ (X:ℝ)^(1/16:ℝ) := by
    apply le_trans _ (FareyBrun.support_cut (by omega : 1≤X) hU)
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0<z)
      (by dsimp only [U₀] at hUmin; omega : 8*(K+2) ≤ 8*(U/1024+2))
  have hrem : (1+2*(FareyBrun.blockCount z:ℝ)) * ((z^(8*(K+2)):ℕ):ℝ)^2 ≤ (X:ℝ)^(1/4:ℝ) := by
    apply (mul_le_mul (hblock z (by omega) hzX) (pow_le_pow_left₀ (by positivity) hW 2)
      (by positivity) (by positivity)).trans_eq
    rw [← Real.rpow_mul_natCast hXpos.le, ← Real.rpow_add hXpos]
    norm_num
  have hsurv := pow_le_pow_left₀ (by positivity) (hc X z hX hzX) 4
  change (c*(X:ℝ)^(-(1/16):ℝ))^4 ≤ primeSurvival z ^ 4 at hsurv
  rw [mul_pow, ← Real.rpow_mul_natCast hXpos.le] at hsurv
  norm_num at hsurv
  have hlen : (X:ℝ) ≤ 8*((b-a+1 : ℕ):ℝ) := by exact_mod_cast hlength
  have hratio : 32 * (X:ℝ)^(1/4:ℝ) ≤ (eulerConstant*c^4) * (X:ℝ)^(3/4:ℝ) := by
    change 32/(eulerConstant*c^4) ≤ (X:ℝ)^(1/2:ℝ) at hlarge
    have h := (div_le_iff₀ (by positivity : 0 < eulerConstant*c^4)).mp hlarge
    have hm := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (X:ℝ)^(1/4:ℝ))
    rwa [mul_right_comm, ← Real.rpow_add hXpos, show (1/2:ℝ)+1/4=3/4 by norm_num,
      mul_comm _ (eulerConstant*c^4)] at hm
  have hmain : (X:ℝ)^(1/4:ℝ) ≤ eulerConstant/4 * ((b-a+1 : ℕ):ℝ) * primeSurvival z^4 := by
    have hxp : (X:ℝ)^(3/4:ℝ) = X * (X:ℝ)^(-(1/4):ℝ) := by
      rw [mul_comm, ← Real.rpow_add_one hXpos.ne']
      norm_num
    rw [hxp] at hratio
    have hm := mul_le_mul hlen hsurv (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hm he.le]
  have hd := euler_lower h6 hloc z
  have hs := hK n z a b h6 hloc (by omega) hab
  have hV := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) (b-a+1))
  constructor <;> nlinarith only [hmain, hV, hs, hrem]


/-- The same small primes are removed from each of the two forms in one summand. -/
def Sifted (z k : ℕ) : Prop :=
  ∀ d ∈ FareyBrun.primes z, (k : ZMod d) ≠ 0 ∧ (k : ZMod d) + 2 ≠ 0

def modelWeight (N z k : ℕ) : ℝ :=
  if N/2 < k ∧ k ≤ N ∧ Sifted z k then (primeSurvival z)⁻¹^2 else 0

private theorem sifted_pair {p q z : ℕ} (hz : 13 ≤ z)
    (hh : ∀ d ∈ FareyBrun.primes z, (p : ZMod d) ∉ bad (p+q) d) :
    Sifted z p ∧ Sifted z q ∧ Cube 7 p ∧ Cube 13 q := by
  have hp7 : 7 ∈ FareyBrun.primes z := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
  have hp13 : 13 ∈ FareyBrun.primes z := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hz⟩,by decide⟩
  have hg7 : (p : ZMod 7) ∈ cubicUnitClasses 7 (p+q) := by
    simpa only [bad, dite_eq_left, notMem_compl, Nat.cast_add] using hh 7 hp7
  have hg13 : (q : ZMod 13) ∈ cubicUnitClasses 13 (p+q) := by
    have h := hh 13 hp13
    simp only [bad, dite_eq_right (by decide : (13:ℕ) ≠ 7), dite_eq_left, notMem_compl,
      mem_map_equiv, Nat.cast_add] at h
    have he : (Equiv.subLeft ((p:ZMod 13)+q)).symm p = q :=
      (Equiv.symm_apply_eq _).mpr (by simp [Equiv.subLeft_apply])
    simpa only [he] using h
  obtain ⟨hu7, hcube7⟩ := mem_cubicUnitClasses.mp hg7
  obtain ⟨hu13, hcube13⟩ := mem_cubicUnitClasses.mp hg13
  have hu (d : ℕ) (hd : d ∈ FareyBrun.primes z) :
      ((p : ZMod d) ≠ 0 ∧ (p : ZMod d)+2 ≠ 0) ∧
      ((q : ZMod d) ≠ 0 ∧ (q : ZMod d)+2 ≠ 0) := by
    by_cases h : d = 7
    · subst d
      simpa [unitClasses, and_assoc] using hu7
    by_cases h' : d = 13
    · subst d
      simpa [unitClasses, and_assoc, and_left_comm, and_comm] using hu13
    have hgood := hh d hd
    simp only [bad, dite_eq_right h, dite_eq_right h', fourRoots, mem_insert, mem_singleton,
      Nat.cast_add, not_or] at hgood
    refine ⟨⟨hgood.1, fun e => hgood.2.1 (eq_neg_iff_add_eq_zero.mpr e)⟩,
      ⟨fun e => hgood.2.2.1 (by rw [e,add_zero]),
       fun e => hgood.2.2.2 (by rw [add_assoc,e,add_zero])⟩⟩
  exact ⟨fun d hd => (hu d hd).1, fun d hd => (hu d hd).2, hcube7, hcube13⟩

private theorem count_le_conv {N n z a b : ℕ} (hz : 13 ≤ z)
    (hwindow : ∀ p ∈ Icc a b, p ≤ n ∧ N/2 < p ∧ p ≤ N ∧ N/2 < n-p ∧ n-p ≤ N) :
    (roughCount a b n z : ℝ) * (primeSurvival z)⁻¹^4 ≤
      convolution (restrictCubes 7 (modelWeight N z)) (restrictCubes 13 (modelWeight N z)) n := by
  let S := (Icc a b).filter fun p : ℕ => ∀ d ∈ FareyBrun.primes z, (p : ZMod d) ∉ bad n d
  let F := fun p q => restrictCubes 7 (modelWeight N z) p * restrictCubes 13 (modelWeight N z) q
  have hs : S ⊆ range n.succ := fun p hp => mem_range.mpr (Nat.lt_succ_of_le
    (hwindow p (mem_filter.mp hp).1).1)
  have term (p : ℕ) (hp : p ∈ S) : F p (n-p) = (primeSurvival z)⁻¹^4 := by
    obtain ⟨hmem, hgood⟩ := mem_filter.mp hp
    obtain ⟨hpn, hp1, hp2, hq1, hq2⟩ := hwindow p hmem
    have hn : p + (n-p) = n := by omega
    obtain ⟨hsp,hsq,hcp,hcq⟩ := sifted_pair (p:=p) (q:=n-p) hz (by simpa only [hn] using hgood)
    simp only [F,restrictCubes, ite_eq_left hcp, ite_eq_left hcq, modelWeight,
      ite_eq_left (And.intro hp1 (And.intro hp2 hsp)), ite_eq_left (And.intro hq1 (And.intro hq2 hsq))]
    ring
  have hnonneg (d k : ℕ) : 0 ≤ restrictCubes d (modelWeight N z) k := by
    unfold restrictCubes modelWeight
    split_ifs <;> positivity
  change (S.card:ℝ) * _ ≤ ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n, F t.1 t.2
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  calc
    _ = ∑ _p ∈ S, (primeSurvival z)⁻¹^4 := by simp
    _ = ∑ p ∈ S, F p (n-p) := sum_congr rfl fun p hp => (term p hp).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun p _ _ => mul_nonneg (hnonneg 7 p) (hnonneg 13 (n-p))

/-- The normalized rough-pair model has a positive linear convolution on every
locally admissible target in the central window. The second bound keeps its local factors. -/
theorem model_convolution_lower :
    ∃ U₀ : ℕ, 0 < U₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ U : ℕ, U₀ ≤ U → ∀ᶠ N : ℕ in Filter.atTop,
      ∀ n : ℕ, 5*N ≤ 4*n → 4*n ≤ 7*N → Nat.mod n 6 = 4 → Compatible n →
      let z := FareyBrun.cut N U
      let conv := convolution (restrictCubes 7 (modelWeight N z)) (restrictCubes 13 (modelWeight N z)) n
      c * N ≤ conv ∧ (N:ℝ) * localProduct n z / (32 * primeSurvival z^4) ≤ conv := by
  obtain ⟨U₀,hU₀,c,hc,hs⟩ := power_cutoff_count
  refine ⟨U₀,hU₀,c/8,by positivity,?_⟩
  intro U hU
  filter_upwards [hs U hU, Filter.eventually_ge_atTop (96:ℕ)] with N hN h96
  intro n hn₁ hn₂ h6 hcompat
  let a := n/2-N/12
  let b := n/2+N/12
  let z := FareyBrun.cut N U
  have hab : a ≤ b := by dsimp [a,b]; omega
  have hlen : N ≤ 8*(b-a+1) := by dsimp [a,b]; omega
  have hwin (p : ℕ) (hp : p ∈ Icc a b) :
      p ≤ n ∧ N/2 < p ∧ p ≤ N ∧ N/2 < n-p ∧ n-p ≤ N := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hp
    dsimp only [a,b] at h₁ h₂
    omega
  have hp := count_le_conv hN.1 hwin
  obtain ⟨hcount,hfactor⟩ := hN.2 n a b h6 hcompat hab hlen
  have hl : (N:ℝ) ≤ 8*((b-a+1 : ℕ):ℝ) := by exact_mod_cast hlen
  have hV := survival_pos z
  have hloc := (mul_pos (Real.exp_pos _) (pow_pos hV 4)).le.trans (euler_lower h6 hcompat z)
  change _ ≤ _ ∧ _ ≤ _
  constructor
  · apply le_trans _ hp
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hV 4)]
    nlinarith only [hcount, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hc.le)
      (pow_pos hV 4).le]
  · apply le_trans _ hp
    rw [inv_pow, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (pow_pos hV 4)).mpr
    have hm : (N:ℝ) * localProduct n z ≤ roughCount a b n z * 32 := by
      nlinarith only [mul_le_mul_of_nonneg_right hl hloc, hfactor]
    nlinarith only [mul_le_mul_of_nonneg_right hm (pow_pos hV 4).le]

private def discriminantPart (n : ℕ) := n*(n+2)*(n+4)

def ordinaryFactor (n p : ℕ) : ℝ :=
  (1-((fourRoots n p).card:ℝ)/p) / (1-(p:ℝ)⁻¹)^4

def finiteSeries (n Y : ℕ) : ℝ := ∏ p ∈ FareyBrun.primes Y, ordinaryFactor n p

private theorem numerator_nonneg {p : ℕ} (hp : p.Prime) (n : ℕ) :
    0 ≤ 1-((fourRoots n p).card:ℝ)/p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have h : (fourRoots n p).card ≤ p := by simpa using (card_le_univ (fourRoots n p))
  rw [sub_nonneg, div_le_one (by exact_mod_cast hp.pos)]
  exact_mod_cast h

private theorem factor_nonneg {p : ℕ} (hp : p.Prime) (n : ℕ) : 0 ≤ ordinaryFactor n p :=
  div_nonneg (numerator_nonneg hp n) (by positivity)

private theorem distinct_roots {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hD : ¬p ∣ discriminantPart n) : (fourRoots n p).card = 4 := by
  simp only [discriminantPart,hp.dvd_mul,not_or] at hD
  have hn : (n:ZMod p) ≠ 0 := fun e => hD.1.1 ((ZMod.natCast_eq_zero_iff ..).mp e)
  have hn2 : (n:ZMod p)+2 ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      ((not_congr (ZMod.natCast_eq_zero_iff (n+2) p)).mpr hD.1.2)
  have hn4 : (n:ZMod p)+4 ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      ((not_congr (ZMod.natCast_eq_zero_iff (n+4) p)).mpr hD.2)
  have h₂ : (2:ZMod p) ≠ 0 := by
    have hd : ¬p ∣ 2 := fun e => (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) e)
    exact (not_congr (ZMod.natCast_eq_zero_iff 2 p)).mpr hd
  have h₀ : (0:ZMod p) ≠ -2 := fun e => h₂ (by linear_combination e)
  have h₁ : (-2:ZMod p) ≠ n := fun e => hn2 (by linear_combination -e)
  have h₃ : (-2:ZMod p) ≠ (n:ZMod p)+2 := fun e => hn4 (by linear_combination -e)
  have h₄ : (n:ZMod p) ≠ (n:ZMod p)+2 := fun e => h₂ (by linear_combination -e)
  simp [fourRoots,card_insert_of_notMem,h₀,hn.symm,hn2.symm,h₁,h₃,h₄]

private theorem generic_factor_le_one {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hD : ¬p ∣ discriminantPart n) : ordinaryFactor n p ≤ 1 := by
  let x := (p:ℝ)⁻¹
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  rw [ordinaryFactor,distinct_roots hp hp5 hD,div_le_one (pow_pos (sub_pos.mpr hx1) 4)]
  change 1-(4:ℝ)/p ≤ (1-x)^4
  rw [div_eq_mul_inv]
  change 1-4*x ≤ (1-x)^4
  nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx1.le), sq_nonneg (x^2),sq_nonneg x]

private theorem factor_le_exp {p z : ℕ} (hz : 13 ≤ z) (hzp : z < p) (n : ℕ) :
    ordinaryFactor n p ≤ Real.exp (8/(z:ℝ)) := by
  let x := (p:ℝ)⁻¹
  have hzp' : (z:ℝ) < p := by exact_mod_cast hzp
  have hz' : (13:ℝ) ≤ z := by exact_mod_cast hz
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have h13 : x ≤ 1/13 := by
    simpa only [x,one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<13) (hz'.trans hzp'.le)
  have hv : 0 < 1-x := by linarith
  have hl := gap_exp hx (by linarith : x ≤ 12/13)
  have h₁ : -4*Real.log (1-x) ≤ 8/(z:ℝ) := by
    have hxz : x ≤ 1/(z:ℝ) := by
      simpa only [x,one_div] using one_div_le_one_div_of_le (by linarith : (0:ℝ)<z) hzp'.le
    linarith [mul_le_mul_of_nonneg_right h13 hx,show (8:ℝ)/z=8*(1/z) by ring]
  have hpow : ((1-x)^4)⁻¹ ≤ Real.exp (8/(z:ℝ)) := by
    have he := Real.exp_le_exp.mpr h₁
    rw [show -4*Real.log (1-x) = -(4*Real.log (1-x)) by ring,Real.exp_neg,
      show (4:ℝ) = (4:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hv] at he
    exact he
  apply le_trans _ hpow
  unfold ordinaryFactor
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))

private theorem large_prime_count {N U n : ℕ} (hN : 8 ≤ N) (hU : 0 < U)
    (hn : 0 < n) (hn' : n ≤ 2*N) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, FareyBrun.cut N U < p ∧ p.Prime ∧ p ∣ discriminantPart n) :
    Q.card ≤ 6*U := by
  let z := FareyBrun.cut N U
  have hD : 0 < discriminantPart n := by unfold discriminantPart; positivity
  have hsub : Q ⊆ (discriminantPart n).primeFactors := fun p hp =>
    (hQ p hp).2.1.mem_primeFactors (hQ p hp).2.2 hD.ne'
  have hprod : (z+1)^Q.card ≤ ∏ p ∈ Q, p := by
    calc
      _ = ∏ _p ∈ Q, (z+1) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hp => Nat.succ_le_of_lt (hQ p hp).1
  have hdiv := (prod_dvd_prod_of_subset Q _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  have hDupper : discriminantPart n ≤ N^6 := by
    have hb : n+4 ≤ N^2 := by nlinarith [Nat.mul_le_mul_right N (by omega : 4 ≤ N)]
    calc
      n*(n+2)*(n+4) ≤ N^2*N^2*N^2 := by gcongr <;> omega
      _ = _ := by ring
  have hcut : N < (z+1)^U := by
    have ht := Nat.lt_floor_add_one ((N:ℝ)^(1/(U:ℝ)))
    have h := pow_lt_pow_left₀ ht (by positivity) hU.ne'
    rw [one_div,Real.rpow_inv_natCast_pow (by positivity) hU.ne'] at h
    dsimp only [z,FareyBrun.cut]
    rw [one_div]
    exact_mod_cast h
  by_contra! h
  have hpow : N^6 < (z+1)^(6*U) := by
    rw [Nat.mul_comm 6 U,pow_mul]
    exact Nat.pow_lt_pow_left hcut (by decide)
  have he := (Nat.pow_le_pow_right (by omega : 0<z+1) h.le).trans
    (hprod.trans ((Nat.le_of_dvd hD hdiv).trans hDupper))
  omega

private theorem primes_mono {z Y : ℕ} (h : z ≤ Y) : FareyBrun.primes z ⊆ FareyBrun.primes Y := by
  intro p hp
  obtain ⟨hI,hp⟩ := mem_filter.mp hp
  have hi := mem_Icc.mp hI
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hi.1,hi.2.trans h⟩,hp⟩

private theorem large_divisor_range {p z Y : ℕ} (h : p ∈ FareyBrun.primes Y \ FareyBrun.primes z) :
    z < p ∧ p.Prime := by
  obtain ⟨hy,hz⟩ := mem_sdiff.mp h
  have hp := (mem_filter.mp hy).2
  exact ⟨lt_of_not_ge (fun hle => hz (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hle⟩,hp⟩)),hp⟩

private theorem masked_series {n z : ℕ} (hz : 13 ≤ z) (h6 : Nat.mod n 6 = 4) (hc : Compatible n) :
    finiteSeries n z ≤ 169 * (localProduct n z / primeSurvival z^4) := by
  let P := FareyBrun.primes z
  let u := fun p : ℕ => 1-((fourRoots n p).card:ℝ)/p
  let mask := fun p : ℕ => (if p=7 then 13 else 1 : ℝ)*(if p=13 then 13 else 1 : ℝ)
  have h7 : 7 ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
  have h13 : 13 ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hz⟩,by decide⟩
  have hm : ∏ p ∈ P, mask p = 169 := by
    simp only [mask,prod_mul_distrib,prod_ite_eq',ite_eq_left h7,ite_eq_left h13]
    norm_num
  have h (p : ℕ) (hp : p ∈ P) : u p ≤ mask p * (1-density n p) := by
    have hw := (weight_bounds (mem_filter.mp hp).2 h6 hc).2.1
    have hu : u p ≤ 1 := sub_le_self _ (by positivity)
    by_cases heq : p=7 ∨ p=13
    · rcases heq with rfl|rfl <;> norm_num [mask] <;> linarith
    · obtain ⟨h₁,h₂⟩ := not_or.mp heq
      simp [u,mask,density,bad,h₁,h₂]
  have hprod := prod_le_prod₀ (s:=P) (fun p hp => numerator_nonneg (mem_filter.mp hp).2 n) h
  rw [prod_mul_distrib,hm] at hprod
  unfold finiteSeries ordinaryFactor
  rw [prod_div_distrib,prod_pow]
  change (∏ p ∈ P, u p)/primeSurvival z^4 ≤ _
  calc
    _ ≤ (169 * localProduct n z) / primeSurvival z^4 :=
      div_le_div_of_nonneg_right hprod (by positivity)
    _ = _ := by ring

private theorem series_upper {N U n Y : ℕ} (hN : 8 ≤ N) (hU : 0 < U) (hn : 0 < n)
    (hn' : n ≤ 2*N) (h6 : Nat.mod n 6 = 4) (hc : Compatible n)
    (hz : 13 ≤ FareyBrun.cut N U) (hzU : 48*U ≤ FareyBrun.cut N U)
    (hzY : FareyBrun.cut N U ≤ Y) :
    finiteSeries n Y ≤ (Real.exp 1 * 169) *
      (localProduct n (FareyBrun.cut N U) / primeSurvival (FareyBrun.cut N U)^4) := by
  let z := FareyBrun.cut N U
  let R := FareyBrun.primes Y \ FareyBrun.primes z
  let Q := R.filter fun p => p ∣ discriminantPart n
  have hcard : Q.card ≤ 6*U := large_prime_count hN hU hn hn' Q (by
    intro p hp
    obtain ⟨hr,hd⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := large_divisor_range hr
    exact ⟨h₁,h₂,hd⟩)
  have htail : ∏ p ∈ R, ordinaryFactor n p ≤ Real.exp 1 := by
    calc
      _ ≤ ∏ p ∈ R, (if p ∈ Q then Real.exp (8/(z:ℝ)) else 1) := by
        apply prod_le_prod₀ (fun p hp => factor_nonneg (large_divisor_range hp).2 n)
        intro p hp
        obtain ⟨hzp,hprime⟩ := large_divisor_range hp
        by_cases hq : p ∈ Q
        · rw [ite_eq_left hq]
          exact factor_le_exp hz hzp n
        · rw [ite_eq_right hq]
          exact generic_factor_le_one hprime (by dsimp only [z] at hzp; omega)
            (fun hd => hq (mem_filter.mpr ⟨hp,hd⟩))
      _ = Real.exp ((Q.card:ℝ)*(8/(z:ℝ))) := by
        rw [prod_ite_mem,inter_eq_right.mpr (filter_subset ..),prod_const,← Real.exp_nat_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [← mul_div_assoc,div_le_one (by exact_mod_cast (by dsimp [z]; omega : 0<z))]
        exact_mod_cast (by dsimp only [z]; omega : Q.card*8 ≤ z)
  have hpos : 0 ≤ finiteSeries n z := prod_nonneg fun p hp => factor_nonneg (mem_filter.mp hp).2 n
  calc
    _ = (∏ p ∈ R, ordinaryFactor n p) * finiteSeries n z := (prod_sdiff (primes_mono hzY)).symm
    _ ≤ Real.exp 1 * (169 * (localProduct n z / primeSurvival z^4)) :=
      mul_le_mul htail (masked_series hz h6 hc) hpos (Real.exp_pos _).le
    _ = _ := by ring

/-- Beyond n+5 the unmasked local factors lie in the unit interval. -/
def singularSeries (n : ℕ) : ℝ := ⨅ j : ℕ, finiteSeries n (n+5+j)

private theorem series_bounded (n : ℕ) : BddBelow (Set.range (fun j : ℕ => finiteSeries n (n+5+j))) :=
  ⟨0,fun _ ⟨_,h⟩ => h ▸ prod_nonneg (fun _ hp => factor_nonneg (mem_filter.mp hp).2 n)⟩

theorem series_converges {n : ℕ} (hn : 0 < n) :
    Filter.Tendsto (fun j : ℕ => finiteSeries n (n+5+j)) Filter.atTop (nhds (singularSeries n)) := by
  apply tendsto_atTop_ciInf _ (series_bounded n)
  intro i j hij
  let P := FareyBrun.primes (n+5+i)
  let Q := FareyBrun.primes (n+5+j)
  have hsub : P ⊆ Q := primes_mono (by omega)
  exact prod_le_prod_of_subset_of_le_one₀ hsub (fun p hp => factor_nonneg (mem_filter.mp hp).2 n)
    (fun p hp ho => by
      obtain ⟨hlt,hp'⟩ := large_divisor_range (mem_sdiff.mpr ⟨hp,ho⟩ : p ∈ Q \ P)
      apply generic_factor_le_one hp' (by omega)
      simp only [discriminantPart,hp'.dvd_mul,not_or]
      exact ⟨⟨fun h => (by omega : ¬p ≤ n) (Nat.le_of_dvd hn h),
        fun h => (by omega : ¬p ≤ n+2) (Nat.le_of_dvd (by omega) h)⟩,
        fun h => (by omega : ¬p ≤ n+4) (Nat.le_of_dvd (by omega) h)⟩)

/-- The central model dominates the completed ordinary singular series, uniformly
in the admissible target and with the cubic masks on opposite summands. -/
theorem model_singular_lower :
    ∃ U₀ : ℕ, 0 < U₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ U : ℕ, U₀ ≤ U → ∀ᶠ N : ℕ in Filter.atTop,
      ∀ n : ℕ, 5*N ≤ 4*n → 4*n ≤ 7*N → Nat.mod n 6 = 4 → Compatible n →
      let m := modelWeight N (FareyBrun.cut N U)
      (N:ℝ)*(1+singularSeries n) ≤ C * convolution (restrictCubes 7 m) (restrictCubes 13 m) n := by
  obtain ⟨U₀,hU₀,c,hc,h⟩ := model_convolution_lower
  let A := Real.exp 1 * 169
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨U₀,hU₀,1/c+32*A,by positivity,?_⟩
  intro U hUmin
  have hU := hU₀.trans_le hUmin
  have hcut := ((tendsto_rpow_atTop (by positivity : (0:ℝ)<1/(U:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((48*U+13 : ℕ):ℝ)
  filter_upwards [h U hUmin,hcut,Filter.eventually_ge_atTop (8:ℕ)] with N hN hz h8
  intro n hlo hhi h6 hadm
  let z := FareyBrun.cut N U
  let conv := convolution (restrictCubes 7 (modelWeight N z)) (restrictCubes 13 (modelWeight N z)) n
  have hz' : 48*U+13 ≤ z := Nat.le_floor hz
  have hs := (ciInf_le (series_bounded n) z).trans (series_upper (Y:=n+5+z) h8 hU
    (by omega) (by omega) h6 hadm (by omega) (by omega) (by omega))
  change singularSeries n ≤ A * (localProduct n z / primeSurvival z^4) at hs
  obtain ⟨hlin,hrel⟩ := hN n hlo hhi h6 hadm
  change c * N ≤ conv at hlin
  change (N:ℝ) * localProduct n z / (32 * primeSurvival z^4) ≤ conv at hrel
  have h₁ : (N:ℝ) ≤ conv/c := (le_div_iff₀ hc).mpr (by linarith)
  have h₂ : (N:ℝ)*singularSeries n ≤ 32*A*conv := calc
    _ ≤ (N:ℝ) * (A * (localProduct n z / primeSurvival z^4)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (32*A) * ((N:ℝ) * localProduct n z / (32*primeSurvival z^4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrel (by positivity)
  change (N:ℝ)*(1+singularSeries n) ≤ (1/c+32*A)*conv
  rw [div_eq_mul_inv] at h₁
  rw [one_div]
  nlinarith only [h₁,h₂]

end RoughModel

namespace ChenSieve

open Finset

def squareHit (z k : ℕ) : Prop := ∃ p : ℕ, z < p ∧ p.Prime ∧ p^2 ∣ k

/-- A switched triple, with its smallest factor in the indicated interval. -/
def triple (lo hi y k : ℕ) : Prop :=
  ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ lo < a ∧ a ≤ hi ∧
    a ≤ b ∧ y < b ∧ b ≤ c ∧ k = a*b*c

def medium (y k : ℕ) := k.primeFactors.filter (· ≤ y)

def signedWeight (z y k : ℕ) : ℝ :=
  if ∀ p ∈ k.primeFactors, z < p then
    1 - ((medium y k).card : ℝ)/2 - (if triple z y y k then 1/2 else 0) -
      (if triple y k y k then 1 else 0) else 0

private theorem split_factors {k : ℕ} (hk : 2 < k.primeFactorsList.length) :
    ∃ a b c t, k.primeFactorsList = a::b::c::t := by
  cases h : k.primeFactorsList with
  | nil => simp [h] at hk
  | cons a l =>
    cases l with
    | nil => simp [h] at hk
    | cons b l =>
      cases l with
      | nil => simp [h] at hk
      | cons c t => exact ⟨a,b,c,t,rfl⟩

/-- The shifted almost-prime indicator dominates the finite Chen sieve after the
large square divisors are counted. Multiplicities are retained in the indicator. -/
theorem signed_le_indicator {z y k : ℕ} (hk : 0 < k) (hsize : k ≤ z*y^3) :
    signedWeight z y k ≤ (if k.primeFactorsList.length ≤ 2 then 1 else 0) +
      (if squareHit z k then 1 else 0) := by
  have h₁ : 0 ≤ (if triple z y y k then 1/2 else 0 : ℝ) := by split <;> norm_num
  have h₂ : 0 ≤ (if triple y k y k then 1 else 0 : ℝ) := by split <;> norm_num
  have hm : 0 ≤ ((medium y k).card : ℝ) := by positivity
  have hE : 0 ≤ (if squareHit z k then 1 else 0 : ℝ) := by split <;> norm_num
  unfold signedWeight
  split
  next hrough =>
    by_cases hl : k.primeFactorsList.length ≤ 2
    · rw [ite_eq_left hl]
      linarith
    rw [ite_eq_right hl, zero_add]
    by_cases hs : squareHit z k
    · rw [ite_eq_left hs]; linarith
    rw [ite_eq_right hs]
    have hsf : Squarefree k := by
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p hp hd
      have hpk := (dvd_mul_right p p).trans hd
      exact hs ⟨p,hrough p (hp.mem_primeFactors hpk hk.ne'),hp,by simpa [sq] using hd⟩
    obtain ⟨a,b,c,t,hf⟩ := split_factors (by omega : 2 < k.primeFactorsList.length)
    have member (p : ℕ) (h : p ∈ a::b::c::t) : p ∈ k.primeFactors :=
      Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (hf ▸ h)
    have ha := member a (by simp)
    have hb := member b (by simp)
    have hc := member c (by simp)
    have hord := (Nat.primeFactorsList_sorted k).pairwise
    rw [hf] at hord
    simp only [List.pairwise_cons] at hord
    have hab : a ≤ b := hord.1 b (by simp)
    have hbc : b ≤ c := hord.2.1 c (by simp)
    have hne : a ≠ b := by
      have hd := hsf.nodup_primeFactorsList
      rw [hf] at hd
      exact fun e => (List.nodup_cons.mp hd).1 (by simp [e])
    by_cases hby : b ≤ y
    · have hpair : ({a,b} : Finset ℕ) ⊆ medium y k := by
        intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · exact mem_filter.mpr ⟨ha,hab.trans hby⟩
        · obtain rfl := mem_singleton.mp hp
          exact mem_filter.mpr ⟨hb,hby⟩
      have hcard : 2 ≤ (medium y k).card := by simpa [hne] using card_le_card hpair
      have hh : (2:ℝ) ≤ (medium y k).card := by exact_mod_cast hcard
      linarith
    have hza := hrough a ha
    have hproduct := Nat.prod_primeFactorsList hk.ne'
    rw [hf] at hproduct
    have ht : t = [] := by
      cases t with
      | nil => rfl
      | cons d ts =>
        have hcd : c ≤ d := hord.2.2.1 d (by simp)
        have hdvd : a*b*c*d ∣ k := ⟨ts.prod, by simpa [Nat.mul_assoc] using hproduct.symm⟩
        have hzlt : z*y^3 < a*b*c*d := calc
          z*y^3 = z*y*y*y := by ring
          _ ≤ z*b*c*d := by gcongr <;> omega
          _ < a*b*c*d := by
            have hbp := (Nat.prime_of_mem_primeFactors hb).pos
            have hcp := (Nat.prime_of_mem_primeFactors hc).pos
            have hdp : 0 < d := by omega
            gcongr
        exact False.elim (hzlt.not_ge ((Nat.le_of_dvd hk hdvd).trans hsize))
    subst t
    have heq : k = a*b*c := by simpa [Nat.mul_assoc] using hproduct.symm
    have hpA := Nat.prime_of_mem_primeFactors ha
    have hpB := Nat.prime_of_mem_primeFactors hb
    have hpC := Nat.prime_of_mem_primeFactors hc
    by_cases hay : a ≤ y
    · have htr : triple z y y k := ⟨a,b,c,hpA,hpB,hpC,hza,hay,hab,by omega,hbc,heq⟩
      rw [ite_eq_left htr]
      have hcard : 0 < (medium y k).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hay⟩⟩
      have hh : (1:ℝ) ≤ (medium y k).card := by exact_mod_cast hcard
      linarith
    · have htr : triple y k y k := ⟨a,b,c,hpA,hpB,hpC,by omega,Nat.le_of_mem_primeFactors ha,
        hab,by omega,hbc,heq⟩
      rw [ite_eq_left htr]
      linarith
  next =>
    split_ifs <;> norm_num

/-- Large square divisors in a positive initial interval have total mass at most M/z. -/
theorem squareHit_card {M z : ℕ} (hz : 0 < z) (hzM : z ≤ M) :
    (((range M.succ).filter fun k => k ≠ 0 ∧ squareHit z k).card : ℝ) ≤ (M:ℝ)/z := by
  let A := fun p : ℕ => (range M.succ).filter fun k => k ≠ 0 ∧ p^2 ∣ k
  have hsub : (range M.succ).filter (fun k => k ≠ 0 ∧ squareHit z k) ⊆
      (Ioc z M).biUnion A := by
    intro k hk
    obtain ⟨hkM,hk₀,p,hzp,hp,hd⟩ := mem_filter.mp hk
    have hpk : p ∣ k := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk₀) hpk
    exact mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨hzp,hle.trans (Nat.le_of_lt_succ (mem_range.mp hkM))⟩,
      mem_filter.mpr ⟨hkM,hk₀,hd⟩⟩
  have hcard := (card_le_card hsub).trans (card_biUnion_le (s:=Ioc z M) (t:=A))
  calc
    _ ≤ ∑ p ∈ Ioc z M, ((A p).card : ℝ) := by
      simpa only [Nat.cast_sum] using (Nat.cast_le (α:=ℝ)).mpr hcard
    _ ≤ ∑ p ∈ Ioc z M, (M:ℝ) * ((p:ℝ)^2)⁻¹ := by
      apply sum_le_sum
      intro p _
      rw [show (A p).card = M/(p^2) from Nat.card_multiples' M (p^2)]
      calc
        _ ≤ (M:ℝ)/((p^2:ℕ):ℝ) := Nat.cast_div_le
        _ = _ := by rw [Nat.cast_pow,div_eq_mul_inv]
    _ = (M:ℝ) * ∑ p ∈ Ioc z M, ((p:ℝ)^2)⁻¹ := (mul_sum (Ioc z M) _ (M:ℝ)).symm
    _ ≤ (M:ℝ) * ((z:ℝ)⁻¹-(M:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub hz.ne' hzM) (by positivity)
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

def chenWeight (N k : ℕ) : ℝ :=
  if N/2 < k ∧ k ≤ N ∧ Chen k then 1 else 0

def switchedWeight (N z y k : ℕ) : ℝ :=
  if N/2 < k ∧ k ≤ N ∧ k.Prime then signedWeight z y (k+2) else 0

private theorem masked_weight_le (N z y d k : ℕ) (hsize : N+2 ≤ z*y^3) :
    restrictCubes d (switchedWeight N z y) k ≤ restrictCubes d (chenWeight N) k +
      (if k ≤ N ∧ squareHit z (k+2) then 1 else 0) := by
  have h₀ : 0 ≤ (if k ≤ N ∧ squareHit z (k+2) then 1 else 0 : ℝ) := by split <;> norm_num
  by_cases hc : Cube d k
  · simp only [restrictCubes, ite_eq_left hc, switchedWeight, chenWeight]
    by_cases hk : N/2 < k ∧ k ≤ N ∧ k.Prime
    · rw [ite_eq_left hk]
      simpa [Chen,hk.1,hk.2.1,hk.2.2] using
        (signed_le_indicator (z:=z) (y:=y) (k:=k+2) (by omega) (by omega))
    · rw [ite_eq_right hk]
      split <;> linarith
  · simpa only [restrictCubes,ite_eq_right hc,zero_add] using h₀

/-- The signed sieve can replace the Chen indicator in convolution with any bounded
nonnegative test, at the cost of the explicitly counted square divisors. -/
theorem switched_convolution {N z y : ℕ} (hz : 0 < z) (hzM : z ≤ N+2)
    (hsize : N+2 ≤ z*y^3) (d n : ℕ) (h : ℕ → ℝ) (H : ℝ)
    (hh : ∀ k, 0 ≤ h k ∧ h k ≤ H) :
    convolution (restrictCubes d (switchedWeight N z y)) h n ≤
      convolution (restrictCubes d (chenWeight N)) h n + (((N+2 : ℕ):ℝ) / z)*H := by
  let S := (range n.succ).filter fun k => k ≤ N ∧ squareHit z (k+2)
  have hS : (S.card:ℝ) ≤ ((N+2 : ℕ):ℝ)/z := by
    apply le_trans _ (squareHit_card hz hzM)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun k => k+2)
    · intro k hk
      obtain ⟨_,hkN,hk'⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_range.mpr (show k+2 < (N+2).succ by omega),
        (by omega : k+2 ≠ 0),hk'⟩
    · intro i _ j _ h; exact Nat.add_right_cancel h
  have herr : (∑ k ∈ range n.succ, if k ≤ N ∧ squareHit z (k+2) then H else 0) =
      (S.card:ℝ)*H := by rw [← sum_filter]; simp [S]
  simp only [convolution,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ ≤ ∑ k ∈ range n.succ, (restrictCubes d (chenWeight N) k * h (n-k) +
        (if k ≤ N ∧ squareHit z (k+2) then H else 0)) := by
      apply sum_le_sum
      intro k _
      have hm := mul_le_mul_of_nonneg_right (masked_weight_le N z y d k hsize) (hh (n-k)).1
      split_ifs at hm ⊢ <;> linarith only [hm,(hh (n-k)).2]
    _ ≤ _ := by
      rw [sum_add_distrib,herr]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hS ((hh 0).1.trans (hh 0).2))

/-- At the one-tenth and eight-twenty-fifths cutoffs the large-square correction
has a power saving, uniformly in the target, cube restriction and test function. -/
theorem switched_convolution_power :
    ∀ᶠ N : ℕ in Filter.atTop,
      let M := N+2
      let z := FareyBrun.cut M 10
      let y := ⌊(M:ℝ)^(8/25:ℝ)⌋₊
      ∀ (d n : ℕ) (h : ℕ → ℝ) (H : ℝ), (∀ k, 0 ≤ h k ∧ h k ≤ H) →
        convolution (restrictCubes d (switchedWeight N z y)) h n ≤
        convolution (restrictCubes d (chenWeight N)) h n + 2*(M:ℝ)^(9/10:ℝ)*H := by
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp (((tendsto_rpow_atTop
    (by norm_num : (0:ℝ)<3/50)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 16)
  filter_upwards [Filter.eventually_ge_atTop T] with N hNT
  dsimp only
  let M := N+2
  let z := FareyBrun.cut M 10
  let y := ⌊(M:ℝ)^(8/25:ℝ)⌋₊
  have hM : (1:ℝ) ≤ M := by exact_mod_cast (by dsimp [M]; omega : 1 ≤ M)
  have hMpos : (0:ℝ) < M := by linarith
  have h₀ : 16 ≤ (M:ℝ)^(3/50:ℝ) := hT M (by dsimp [M]; omega)
  have h₁ : 2 ≤ (M:ℝ)^(1/10:ℝ) := (by norm_num : (2:ℝ) ≤ 16).trans
    (h₀.trans (Real.rpow_le_rpow_of_exponent_le hM (by norm_num)))
  have h₂ : 2 ≤ (M:ℝ)^(8/25:ℝ) :=
    h₁.trans (Real.rpow_le_rpow_of_exponent_le hM (by norm_num))
  have hfloor {x : ℝ} (hx : 2 ≤ x) : x ≤ 2*(⌊x⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hz : (M:ℝ)^(1/10:ℝ) ≤ 2*(z:ℝ) := hfloor h₁
  have hy : (M:ℝ)^(8/25:ℝ) ≤ 2*(y:ℝ) := hfloor h₂
  have hzn : 0 < z := by
    have hpos : 0 < (z:ℝ) := by linarith
    exact_mod_cast hpos
  have hzM := (FareyBrun.cut_le_sqrt M 10 (by dsimp [M]; omega) (by decide)).trans (Nat.sqrt_le_self _)
  have hsize : M ≤ z*y^3 := by
    have h := mul_le_mul hz (pow_le_pow_left₀ (by positivity) hy 3) (by positivity) (by positivity)
    rw [← Real.rpow_mul_natCast hMpos.le, ← Real.rpow_add hMpos,
      show (1/10:ℝ)+8/25*(3:ℕ) = 1+3/50 by norm_num, Real.rpow_add hMpos, Real.rpow_one] at h
    exact_mod_cast (by nlinarith only [h,mul_le_mul_of_nonneg_left h₀ hMpos.le] :
      (M:ℝ) ≤ (z:ℝ)*(y:ℝ)^3)
  have htail : (M:ℝ)/z ≤ 2*(M:ℝ)^(9/10:ℝ) := by
    rw [div_le_iff₀ (by exact_mod_cast hzn : (0:ℝ) < z)]
    have h := mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ (M:ℝ)^(9/10:ℝ))
    rw [← Real.rpow_add hMpos, show (9/10:ℝ)+1/10=1 by norm_num, Real.rpow_one] at h
    linarith
  intro d n h H hh
  exact (switched_convolution hzn hzM hsize d n h H hh).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right htail ((hh 0).1.trans (hh 0).2)))

end ChenSieve

namespace PrimeFourier

open Finset OAI.Problem337.VaughanBilinear

def logPrime (k : ℕ) : ℂ := if k.Prime then (Real.log (k:ℝ) : ℂ) else 0

def exponentialSum (N : ℕ) (f : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (N+1), f k * phase ((k:ℝ)*t)

def minorFrequency (N : ℕ) (x : ℝ) : Prop :=
  let Q := ⌊(N:ℝ)^(1/3:ℝ)⌋₊
  let H : ℕ := 256*Q*(Nat.log 2 (N+2))^2
  ¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
     |Int.fract x - (a:ℝ)/q| ≤ (H:ℝ)/((q:ℝ)*N)

private theorem periodic_prime_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → ∀ x : ℝ, minorFrequency N x →
      ‖exponentialSum N logPrime x‖ ≤ (N:ℝ)^(5/6+ε) := by
  obtain ⟨T,hT⟩ := Conjectures.Goldbach.UnconditionalMinorFiveSixths ε hε
  refine ⟨T,?_⟩
  intro N hN x hx
  have h := hT N hN (Int.fract x) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩ hx
  apply le_trans (le_of_eq (congrArg norm ?_)) h
  apply sum_congr rfl
  intro k _
  have he : phase ((k:ℝ)*x) = phase ((k:ℝ)*Int.fract x) := by
    rw [mul_comm (k:ℝ),mul_comm (k:ℝ),phase_nat_mul,phase_nat_mul,phase_fract]
  rw [he]
  by_cases hp : k.Prime <;> simp [logPrime,hp,phase,Real.fourierChar_apply]

private theorem character_phase {d : ℕ} [NeZero d] (k : ℕ) (j : ZMod d) :
    ZMod.stdAddChar ((k:ZMod d)*j) = phase ((k:ℝ)*j.val/d) := by
  have he : (k:ZMod d)*j = ((k*j.val:ℕ):ℤ) := by simp
  rw [he,ZMod.stdAddChar_coe,phase_eq_geometric_phase]
  congr 1
  push_cast
  ring

private theorem residue_sum (N d : ℕ) [NeZero d] (f : ℕ → ℂ) (t : ℝ) :
    (∑ k ∈ range (N+1), if d ∣ k+2 then f k*phase ((k:ℝ)*t) else 0) =
    (d:ℂ)⁻¹ * ∑ j : ZMod d, phase (2*(j.val:ℝ)/d) * exponentialSum N f (t+j.val/d) := by
  have orth (k : ℕ) : (∑ j : ZMod d, ZMod.stdAddChar ((k:ZMod d)*j)) =
      if d ∣ k then (d:ℂ) else 0 := by
    by_cases hd : d ∣ k
    · simp [(ZMod.natCast_eq_zero_iff k d).mpr hd,hd,ZMod.card]
    · rw [ite_eq_right hd]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d
        ((not_congr (ZMod.natCast_eq_zero_iff k d)).mpr hd))
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  calc
    _ = ∑ k ∈ range (N+1), (d:ℂ)⁻¹ * (∑ j : ZMod d, ZMod.stdAddChar (((k+2:ℕ):ZMod d)*j)) *
          (f k*phase ((k:ℝ)*t)) := by
      apply sum_congr rfl
      intro k _
      rw [orth]
      split_ifs <;> simp [hn]
    _ = _ := by
      simp only [exponentialSum,mul_sum,sum_mul,character_phase]
      simp only [Nat.cast_add,Nat.cast_ofNat]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      have he : phase (((k:ℝ)+2)*j.val/d) * phase ((k:ℝ)*t) =
          phase (2*(j.val:ℝ)/d)*phase ((k:ℝ)*(t+j.val/d)) := by
        simp only [phase,← Circle.coe_mul,← AddChar.map_add_eq_mul]
        congr 2
        ring
      linear_combination (d:ℂ)⁻¹ * f k * he

private theorem residue_bound {N d : ℕ} [NeZero d] {t B : ℝ} (f : ℕ → ℂ)
    (hB : ∀ j : ZMod d, ‖exponentialSum N f (t+j.val/d)‖ ≤ B) :
    ‖∑ k ∈ range (N+1), if d ∣ k+2 then f k*phase ((k:ℝ)*t) else 0‖ ≤ B := by
  rw [residue_sum,norm_mul,norm_inv,Complex.norm_natCast]
  have hsum : ‖∑ j : ZMod d, phase (2*(j.val:ℝ)/d)*exponentialSum N f (t+j.val/d)‖ ≤ (d:ℝ)*B := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _j : ZMod d, B := sum_le_sum fun j _ => by simpa [norm_mul] using hB j
      _ = _ := by simp [ZMod.card]
  have hpos : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq (by field_simp)

def divisorWeight (S : Finset ℕ) (w : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ d ∈ S, if d ∣ k then w d else 0

/-- Fourier cancellation for genuine logarithmically weighted primes with shifted
divisor weights, away from the rational translates of the major arcs. -/
theorem shifted_prime_minor_arcs :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → ∀ S : Finset ℕ, 0 ∉ S →
      (S.card:ℝ) ≤ (N:ℝ)^(1/24:ℝ) → ∀ w : ℕ → ℂ, (∀ d ∈ S, ‖w d‖ ≤ 1) →
      ∀ t : ℝ, (∀ d ∈ S, ∀ j : ZMod d, minorFrequency N (t+j.val/d)) →
      ‖exponentialSum N (fun k => logPrime k * divisorWeight S w (k+2)) t‖ ≤ (N:ℝ)^(11/12:ℝ) := by
  obtain ⟨T,hT⟩ := periodic_prime_bound (by norm_num : (0:ℝ)<1/24)
  refine ⟨max 1 T,?_⟩
  intro N hN S hs hlen w hw t ht
  let F := fun d : ℕ => ∑ k ∈ range (N+1), if d ∣ k+2 then logPrime k * phase ((k:ℝ)*t) else 0
  have heq : exponentialSum N (fun k => logPrime k * divisorWeight S w (k+2)) t =
      ∑ d ∈ S, w d * F d := by
    simp only [exponentialSum,divisorWeight,F,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro k _
    split_ifs <;> ring
  rw [heq]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _d ∈ S, (N:ℝ)^(5/6+1/24:ℝ) := by
      apply sum_le_sum
      intro d hd
      let : NeZero d := ⟨fun h => hs (h ▸ hd)⟩
      have hf : ‖F d‖ ≤ (N:ℝ)^(5/6+1/24:ℝ) := residue_bound logPrime
        (fun j => hT N (by omega) _ (ht d hd j))
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul (hw d hd) hf (norm_nonneg _) zero_le_one
    _ = (S.card:ℝ)*(N:ℝ)^(5/6+1/24:ℝ) := by simp
    _ ≤ (N:ℝ)^(1/24:ℝ)*(N:ℝ)^(5/6+1/24:ℝ) :=
      mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < N) : (0:ℝ)<N)]
      norm_num

private def transform {m : ℕ} [NeZero m] (h : ZMod m → ℂ) (b : ZMod m) : ℂ :=
  ∑ k : ZMod m, h k * ZMod.stdAddChar (b*k)

/-- The indicated frequencies in the finite Fourier expansion of the convolution. -/
def band {m : ℕ} [NeZero m] (A : Finset (ZMod m)) (F h : ZMod m → ℂ) (a : ZMod m) : ℂ :=
  (m:ℂ)⁻¹ * transform (fun b => if b ∈ A then F b * transform h b else 0) (-a)

private theorem inversion {m : ℕ} [NeZero m] (h : ZMod m → ℂ) (a : ZMod m) :
    (m:ℂ)⁻¹ * transform (transform h) (-a) = h a := by
  have orth (u : ZMod m) : ∑ b : ZMod m, ZMod.stdAddChar (u*b) = if u=0 then (m:ℂ) else 0 := by
    split_ifs with hu
    · simp [hu,ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hu)
  have he : transform (transform h) (-a) = ∑ k : ZMod m, h k * ∑ b : ZMod m,
      ZMod.stdAddChar ((k-a)*b) := by
    simp only [transform,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro b _
    rw [mul_assoc,← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [he]
  simp only [orth,sub_eq_zero,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  have h₀ : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp

theorem band_partition {m : ℕ} [NeZero m] (N : ℕ) (f : ℕ → ℂ) (h : ZMod m → ℂ)
    (A : Finset (ZMod m)) (a : ZMod m) :
    let F := fun b : ZMod m => exponentialSum N f (b.val/m)
    band A F h a + band Aᶜ F h a = ∑ k ∈ range (N+1), f k * h (a-k) := by
  dsimp only
  let χ : AddChar (ZMod m) ℂ := ZMod.stdAddChar
  have he (k : ℕ) (b : ZMod m) : phase ((k:ℝ)*(b.val/m)) * χ ((-a)*b) = χ ((-(a-k))*b) := by
    rw [← mul_div_assoc,← character_phase,← AddChar.map_add_eq_mul]
    congr 1
    ring
  calc
    _ = (m:ℂ)⁻¹ * ∑ b : ZMod m, exponentialSum N f (b.val/m) * transform h b * χ ((-a)*b) := by
      unfold band
      rw [← mul_add]
      congr 1
      change (∑ b : ZMod m, _) + (∑ b : ZMod m, _) = _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro b _
      by_cases hb : b ∈ A <;> simp [hb,χ]
    _ = ∑ k ∈ range (N+1), f k * ((m:ℂ)⁻¹ * transform (transform h) (-(a-k))) := by
      change (m:ℂ)⁻¹ * (∑ b : ZMod m, exponentialSum N f (b.val/m) * transform h b * χ ((-a)*b)) =
        ∑ k ∈ range (N+1), f k * ((m:ℂ)⁻¹ * (∑ b : ZMod m, transform h b * χ ((-(a-k))*b)))
      simp only [exponentialSum,sum_mul,mul_sum]
      conv_lhs => rw [sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro b _
      linear_combination (m:ℂ)⁻¹ * f k * transform h b * (he k b)
    _ = _ := by simp only [inversion]

private theorem band_energy {m : ℕ} [NeZero m] (A : Finset (ZMod m)) (F h : ZMod m → ℂ)
    {B : ℝ} (hF : ∀ b ∈ A, ‖F b‖ ≤ B) :
    ∑ a : ZMod m, ‖band A F h a‖^2 ≤ B^2 * ∑ k : ZMod m, ‖h k‖^2 := by
  let g := fun b : ZMod m => if b ∈ A then F b * transform h b else 0
  have parse (v : ZMod m → ℂ) : ∑ a : ZMod m, ‖transform v a‖^2 =
      (m:ℝ)*∑ k : ZMod m, ‖v k‖^2 := B13BoundedStepProductSavingProof.cyclic_weighted_parseval v
  have hneg : ∑ a : ZMod m, ‖transform g (-a)‖^2 = ∑ a : ZMod m, ‖transform g a‖^2 :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  have hh : (∑ b : ZMod m, ‖g b‖^2) ≤ B^2 * ∑ b : ZMod m, ‖transform h b‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro b _
    by_cases hb : b ∈ A
    · simpa only [g,ite_eq_left hb,norm_mul,mul_pow] using
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF b hb) 2) (sq_nonneg ‖transform h b‖)
    · simp only [g,ite_eq_right hb,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      positivity
  rw [parse h] at hh
  have hpos : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  change (∑ a : ZMod m, ‖(m:ℂ)⁻¹ * transform g (-a)‖^2) ≤ _
  simp only [norm_mul,norm_inv,Complex.norm_natCast,mul_pow,← mul_sum,hneg,parse g]
  calc
    _ = (m:ℝ)⁻¹ * ∑ k : ZMod m, ‖g k‖^2 := by field_simp
    _ ≤ (m:ℝ)⁻¹ * (B^2 * ((m:ℝ)*∑ k : ZMod m, ‖h k‖^2)) :=
      mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hpos.le)
    _ = _ := by field_simp

def minorBand (m N : ℕ) [NeZero m] (S : Finset ℕ) : Finset (ZMod m) :=
  univ.filter fun b => ∀ d ∈ S, ∀ j : ZMod d, minorFrequency N ((b.val:ℝ)/m+j.val/d)

/-- On the minor frequencies the exceptional targets of the actual shifted-prime
convolution have a power saving for every test of bounded quadratic mass. -/
theorem minor_convolution_exceptions :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → ∀ S : Finset ℕ, 0 ∉ S → (S.card:ℝ) ≤ (N:ℝ)^(1/24:ℝ) →
      ∀ w : ℕ → ℂ, (∀ d ∈ S, ‖w d‖ ≤ 1) → ∀ (m : ℕ) [NeZero m],
      ∀ h : ZMod m → ℂ, (∑ k : ZMod m, ‖h k‖^2) ≤ N → ∀ η : ℝ, 0 < η →
      let F := fun b : ZMod m => exponentialSum N (fun k => logPrime k * divisorWeight S w (k+2)) (b.val/m)
      (((univ : Finset (ZMod m)).filter fun a => η*N < ‖band (minorBand m N S) F h a‖).card:ℝ) ≤
        (N:ℝ)^(5/6:ℝ)/η^2 := by
  obtain ⟨T,hT⟩ := shifted_prime_minor_arcs
  refine ⟨max 1 T,?_⟩
  intro N hN S hs hlen w hw m _ h hh η hη
  dsimp only
  let F := fun b : ZMod m => exponentialSum N (fun k => logPrime k * divisorWeight S w (k+2)) (b.val/m)
  let A := minorBand m N S
  let E := (univ : Finset (ZMod m)).filter fun a => η*N < ‖band A F h a‖
  have hpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0<N)
  have hmass := (band_energy A F h (fun b hb => hT N (by omega) S hs hlen w hw _
    (mem_filter.mp hb).2)).trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  have hbad : (E.card:ℝ)*(η*N)^2 ≤ ∑ a : ZMod m, ‖band A F h a‖^2 := by
    calc
      _ = ∑ _a ∈ E, (η*N)^2 := by simp
      _ ≤ ∑ a ∈ E, ‖band A F h a‖^2 := sum_le_sum (fun a ha => pow_le_pow_left₀
        (mul_nonneg hη.le hpos.le) (mem_filter.mp ha).2.le 2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => sq_nonneg _)
  have hpow : ((N:ℝ)^(11/12:ℝ))^2*N = (N:ℝ)^(5/6:ℝ)*(N:ℝ)^2 := by
    rw [← Real.rpow_mul_natCast hpos.le,← Real.rpow_add_one hpos.ne',
      ← Real.rpow_add_natCast hpos.ne']
    norm_num
  rw [hpow] at hmass
  change (E.card:ℝ) ≤ _
  apply (le_div_iff₀ (pow_pos hη 2)).mpr
  by_contra! hlarge
  have hlt := mul_lt_mul_of_pos_right hlarge (pow_pos hpos 2)
  nlinarith only [hbad.trans hmass,hlt]

end PrimeFourier

end

end Conjectures.Goldbach.ChenCubicResidueSummands
