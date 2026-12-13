-- Two different streams differ at small exponents
-- ===============================================
-- The bound T covers the tags and the number of segments of both streams.
-- Thinning kills the places whose labels repeat with a small period, and a
-- slot with all its freedom sits at such a place, so the kept slots lose one
-- free coordinate. Indices are kept modulo a small number that preserves the
-- difference at hand. After k rounds every coordinate lies near a sentinel,
-- and the words see each exponent up to a threshold and a residue. The
-- small exponents so found are below a power of the logarithm of the given
-- ones, which bounds the least exponents that tell the streams apart.
import Floor
import Rates

namespace Words

variable {L : Type} {k : Nat}

namespace Drop

theorem le_nsum (f : Nat → Nat) : ∀ (N i : Nat), i < N → f i ≤ nsum f N
  | N+1, i, h => by
    rw [nsum]
    by_cases e : i = N
    · rw [e]; exact Nat.le_add_left _ _
    · exact Nat.le_trans (le_nsum f N i (by omega)) (Nat.le_add_right _ _)

theorem main (F G : Stream L k) (T e : Nat) (wF : F.width ≤ T) (wG : G.width ≤ T) :
    ∀ (j : Nat) (L' : Type) (A : Layer F L') (B : Layer G L') (X P : Nat),
    Frame F T X P → Frame G T X P → P ≤ X → T ≤ X → k ≤ X → 4 ≤ X → 2 * e + 1 ≤ X →
    A.Typed X P → B.Typed X P → A.Loose X j → B.Loose X j →
    ∀ n, (A.word n).length < 4 ^ e → (B.word n).length < 4 ^ e → A.word n ≠ B.word n →
    ∃ m, (∀ i, m i ≤ fin k j X) ∧ A.word m ≠ B.word m
  | 0, _, A, B, X, P, fa, fb, hP, hT, hk, h4, _, ta, tb, la, lb, n, _, _, ne => by
    have fit := rate_room h4 hT hk
    have ea := A.floor fa ta la wF (Nat.lt_succ_of_le fit) n
    have eb := B.floor fb tb lb wG (Nat.lt_succ_of_le fit) n
    refine ⟨_, fun i => ?_, fun h => ne (ea.trans (h.trans eb.symm))⟩
    have pos : 0 < (recall k (X ^ (room k).deg + 1) (X, P)).2 := by
      rw [(recall_le _ _ _ _).1]; exact fa.pos
    exact Nat.le_trans (squash_le _ _ pos) (rate_last h4 (self_pow (room k)) hP)
  | j+1, _, A, B, X, P, fa, fb, hP, hT, hk, h4, hQ, ta, tb, la, lb, n, sa, sb, ne => by
    have hRa := rate_win (W := F.width) h4 hP hT (Nat.le_trans wF hT) hk
    have hRb := rate_win (W := G.width) h4 hP hT (Nat.le_trans wG hT) hk
    obtain ⟨q, q1, q2, sep⟩ := thin_sep (X ^ (win k).deg) e (A.word n) (B.word n) sa sb ne
    have qpos : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos e) q1
    have hXR : X ≤ X ^ (win k).deg := self_pow (win k)
    have hCd := rate_past (k := k) h4 hP hXR
    have hXZ : X ≤ (X ^ (win k).deg) ^ (past k).deg := Nat.le_trans hXR (self_pow (past k))
    have hG := rate_stretch (k := k) h4 hXZ hP hCd hk
    obtain ⟨hq1, hq2⟩ := rate_turn (k := k) qpos h4 hXZ hP
      (Nat.le_trans q2 hQ)
    have zpos : 0 < (X ^ (win k).deg) ^ (past k).deg := Nat.lt_of_lt_of_le (by omega) hXZ
    have up (d : Nat) (hd : d ≤ stretch.deg + (turn k).deg + (beat k).deg) {a : Nat}
        (h : a ≤ ((X ^ (win k).deg) ^ (past k).deg) ^ d) : a ≤ next k X :=
      Nat.le_trans h (Nat.pow_le_pow_right zpos hd)
    have n1 := up stretch.deg (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hG
    have n2 := up (turn k).deg (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hq1
    have n3 := up (beat k).deg (Nat.le_add_left _ _) hq2
    have n4 := up stretch.deg (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (Nat.le_trans hCd (self_pow stretch))
    have hX : X ≤ next k X := Nat.le_trans (Nat.le_add_left _ _) n1
    have rc := (recall_le k (3 * X ^ (win k).deg) X P).1
    have lbm := lift_base (Gauge.mod q qpos) X P k
    have hC0 : X ≤ (recall k (3 * X ^ (win k).deg) (X, P)).1 :=
      Nat.le_trans (lift_base (Gauge.cap (3 * X ^ (win k).deg)) X P k).1
        (lift_base (Gauge.cap 1) _ _ k).1
    have hΓ : 4 * (k * X) + 2 * (recall k (3 * X ^ (win k).deg) (X, P)).1 + 2 * P ≤
        next k X := Nat.le_trans (Nat.le_add_right _ _) n1
    have ppos : 0 < (lift (Gauge.mod q qpos) k (X, P)).2 := by
      rw [(mod_lift q qpos X P k).1]
      exact Nat.mul_pos fa.pos (Nat.one_le_pow _ _ qpos)
    have ta' := A.prune_typed fa ta (X ^ (win k).deg) q qpos n4
      (by rw [rc]; exact lbm.2) n2 (Nat.dvd_refl _)
    have tb' := B.prune_typed fb tb (X ^ (win k).deg) q qpos n4
      (by rw [rc]; exact lbm.2) n2 (Nat.dvd_refl _)
    have la' := A.prune_loose fa ta la hC0 hX
      (fun n s t live h => A.back_typed fa ta (3 * X ^ (win k).deg) live
        (alike_mono (Nat.le_refl _) (by rw [rc]; exact Nat.dvd_refl P) h)) hΓ hRa q
    have lb' := B.prune_loose fb tb lb hC0 hX
      (fun n s t live h => B.back_typed fb tb (3 * X ^ (win k).deg) live
        (alike_mono (Nat.le_refl _) (by rw [rc]; exact Nat.dvd_refl P) h)) hΓ hRb q
    obtain ⟨m, hm, nem⟩ := main F G T e wF wG j _ (A.prune (X ^ (win k).deg) q)
      (B.prune (X ^ (win k).deg) q) (next k X) (lift (Gauge.mod q qpos) k (X, P)).2
      ⟨fa.tags, Nat.le_trans fa.gap hX, Nat.dvd_trans fa.period lbm.2, ppos⟩
      ⟨fb.tags, Nat.le_trans fb.gap hX, Nat.dvd_trans fb.period lbm.2, ppos⟩
      n3 (Nat.le_trans hT hX) (Nat.le_trans hk hX) (Nat.le_trans h4 hX)
      (Nat.le_trans hQ hX) ta' tb' la' lb' n
      (by rw [A.prune_word]; exact Nat.lt_of_le_of_lt (thin_length _ _ _) sa)
      (by rw [B.prune_word]; exact Nat.lt_of_le_of_lt (thin_length _ _ _) sb)
      (by rw [A.prune_word, B.prune_word]; exact sep)
    exact ⟨m, hm, fun h => nem (by rw [A.prune_word, B.prune_word, h])⟩

end Drop

def deep (k T C P : Nat) : Nat :=
  (C + P + T + k + 4 + ((T * (T + 1) ^ k) ^ 4 *
    (4 * (Drop.grade k k * k) + 1) ^ (4 * (Drop.grade k k * k) + 1) *
      2 ^ (C + P + T + k + 4) + 8)) ^ Drop.grade k k

theorem descent (F G : Stream L k) (T C P : Nat)
    (fT : F.tags ≤ T) (gT : G.tags ≤ T) (fW : F.width ≤ T) (gW : G.width ≤ T)
    (fC : F.gap ≤ C) (gC : G.gap ≤ C)
    (fP : F.period ∣ P) (gP : G.period ∣ P) (pos : 0 < P) (n : Nat → Nat)
    (diff : (F.view n).word ≠ (G.view n).word) :
    ∃ m : Nat → Nat, (∀ i, m i ≤ deep k T C P) ∧
      (F.view m).word ≠ (G.view m).word := by
  have tpos : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le
    (F.tagged n _ (Drop.live_spot (F.view n) (Nat.zero_le _))) fT)
  have round (ν : Nat) (n : Nat → Nat) (hν : ∀ g, g < T → n g ≤ ν)
      (diff : (F.view n).word ≠ (G.view n).word) :
      ∃ m : Nat → Nat, (∀ i, m i ≤ (C + P + T + k + 4 +
        (2 * (Nat.log2 (T * (T * ν + 1) ^ k) + 1) + 2)) ^ Drop.grade k k) ∧
        (F.view m).word ≠ (G.view m).word := by
    have small : T * (T * ν + 1) ^ k < 4 ^ (Nat.log2 (T * (T * ν + 1) ^ k) + 1) :=
      Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_left (by omega) _)
    have fa : Drop.Frame F T (C + P + T + k + 4 +
        (2 * (Nat.log2 (T * (T * ν + 1) ^ k) + 1) + 2)) P := ⟨fT, by omega, fP, pos⟩
    have fb : Drop.Frame G T (C + P + T + k + 4 +
        (2 * (Nat.log2 (T * (T * ν + 1) ^ k) + 1) + 2)) P := ⟨gT, by omega, gP, pos⟩
    obtain ⟨m, hm, ne⟩ := Drop.main F G T _ fW gW k _ (Drop.ground F) (Drop.ground G) _ P
      fa fb (by omega) (by omega) (by omega) (by omega) (by omega) fa.ground fb.ground
      (fun _ s _ => Drop.free_le s) (fun _ s _ => Drop.free_le s) n
      (Nat.lt_of_le_of_lt ((Drop.ground F).short fa fW hν) small)
      (Nat.lt_of_le_of_lt ((Drop.ground G).short fb gW hν) small)
      (fun h => diff (Drop.ground_eq h))
    refine ⟨m, fun i => ?_, fun h => ne ?_⟩
    · rw [← Drop.fin_eq]; exact hm i
    · rw [Drop.ground_word, Drop.ground_word, h]
  have climb : ∀ (ν : Nat) (n : Nat → Nat), (∀ i, n i ≤ ν) →
      (F.view n).word ≠ (G.view n).word →
      ∃ m : Nat → Nat, (∀ i, m i ≤ deep k T C P) ∧ (F.view m).word ≠ (G.view m).word := by
    intro ν
    induction ν using Nat.strongRecOn with
    | _ ν ih =>
      intro n hn diff
      by_cases le : ν ≤ deep k T C P
      · exact ⟨n, fun i => Nat.le_trans (hn i) le, diff⟩
      · obtain ⟨m, hm, ne⟩ := round ν n (fun g _ => hn g) diff
        by_cases lt : (C + P + T + k + 4 +
            (2 * (Nat.log2 (T * (T * ν + 1) ^ k) + 1) + 2)) ^ Drop.grade k k < ν
        · exact ih _ lt m hm ne
        · refine absurd ?_ le
          exact Drop.escape T k (Drop.grade k k) (C + P + T + k + 4)
            (Nat.log2 (T * (T * ν + 1) ^ k) + 1) ν
            (by
              rw [Nat.add_sub_cancel]
              exact Nat.log2_self_le (Nat.ne_of_gt (Nat.mul_pos tpos
                (Nat.one_le_pow _ _ (Nat.succ_pos _)))))
            (Nat.le_of_not_lt lt)
  obtain ⟨m, hm, ne⟩ := round (Drop.nsum n T) n (fun g hg => Drop.le_nsum n T g hg) diff
  exact climb _ m hm ne

end Words
