import Kepler.Analytic.Cells.ZTSupport

/-!
# (Q7) for a 4-cell with `y₂ < 2h₋`, from `ZTGIJCF4 i₃ i₄ i₅ i₆ 1821661595`

Written by a script: the case split of the entries 645 to 806 over `y₁` (below or above `2.52`) and
`y₃, …, y₆` (below `2h₋`, in `[2h₋, 2.52]`, above `2.52`). The entry states `γ₄/w - 0.005 m > a₅ + b₅ α` or
`R² > 2`, and `g ≥ γ₄/w - 0.005 m` (`g4_ge_zt`).
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-- The entries `ZTGIJCF4 i₃ i₄ i₅ i₆ 1821661595 split(…)`. -/
structure EntriesZT : Prop where
  e645 : Entry0645
  e646 : Entry0646
  e647 : Entry0647
  e648 : Entry0648
  e649 : Entry0649
  e650 : Entry0650
  e651 : Entry0651
  e652 : Entry0652
  e653 : Entry0653
  e654 : Entry0654
  e655 : Entry0655
  e656 : Entry0656
  e657 : Entry0657
  e658 : Entry0658
  e659 : Entry0659
  e660 : Entry0660
  e661 : Entry0661
  e662 : Entry0662
  e663 : Entry0663
  e664 : Entry0664
  e665 : Entry0665
  e666 : Entry0666
  e667 : Entry0667
  e668 : Entry0668
  e669 : Entry0669
  e670 : Entry0670
  e671 : Entry0671
  e672 : Entry0672
  e673 : Entry0673
  e674 : Entry0674
  e675 : Entry0675
  e676 : Entry0676
  e677 : Entry0677
  e678 : Entry0678
  e679 : Entry0679
  e680 : Entry0680
  e681 : Entry0681
  e682 : Entry0682
  e683 : Entry0683
  e684 : Entry0684
  e685 : Entry0685
  e686 : Entry0686
  e687 : Entry0687
  e688 : Entry0688
  e689 : Entry0689
  e690 : Entry0690
  e691 : Entry0691
  e692 : Entry0692
  e693 : Entry0693
  e694 : Entry0694
  e695 : Entry0695
  e696 : Entry0696
  e697 : Entry0697
  e698 : Entry0698
  e699 : Entry0699
  e700 : Entry0700
  e701 : Entry0701
  e702 : Entry0702
  e703 : Entry0703
  e704 : Entry0704
  e705 : Entry0705
  e706 : Entry0706
  e707 : Entry0707
  e708 : Entry0708
  e709 : Entry0709
  e710 : Entry0710
  e711 : Entry0711
  e712 : Entry0712
  e713 : Entry0713
  e714 : Entry0714
  e715 : Entry0715
  e716 : Entry0716
  e717 : Entry0717
  e718 : Entry0718
  e719 : Entry0719
  e720 : Entry0720
  e721 : Entry0721
  e722 : Entry0722
  e723 : Entry0723
  e724 : Entry0724
  e725 : Entry0725
  e726 : Entry0726
  e727 : Entry0727
  e728 : Entry0728
  e729 : Entry0729
  e730 : Entry0730
  e731 : Entry0731
  e732 : Entry0732
  e733 : Entry0733
  e734 : Entry0734
  e735 : Entry0735
  e736 : Entry0736
  e737 : Entry0737
  e738 : Entry0738
  e739 : Entry0739
  e740 : Entry0740
  e741 : Entry0741
  e742 : Entry0742
  e743 : Entry0743
  e744 : Entry0744
  e745 : Entry0745
  e746 : Entry0746
  e747 : Entry0747
  e748 : Entry0748
  e749 : Entry0749
  e750 : Entry0750
  e751 : Entry0751
  e752 : Entry0752
  e753 : Entry0753
  e754 : Entry0754
  e755 : Entry0755
  e756 : Entry0756
  e757 : Entry0757
  e758 : Entry0758
  e759 : Entry0759
  e760 : Entry0760
  e761 : Entry0761
  e762 : Entry0762
  e763 : Entry0763
  e764 : Entry0764
  e765 : Entry0765
  e766 : Entry0766
  e767 : Entry0767
  e768 : Entry0768
  e769 : Entry0769
  e770 : Entry0770
  e771 : Entry0771
  e772 : Entry0772
  e773 : Entry0773
  e774 : Entry0774
  e775 : Entry0775
  e776 : Entry0776
  e777 : Entry0777
  e778 : Entry0778
  e779 : Entry0779
  e780 : Entry0780
  e781 : Entry0781
  e782 : Entry0782
  e783 : Entry0783
  e784 : Entry0784
  e785 : Entry0785
  e786 : Entry0786
  e787 : Entry0787
  e788 : Entry0788
  e789 : Entry0789
  e790 : Entry0790
  e791 : Entry0791
  e792 : Entry0792
  e793 : Entry0793
  e794 : Entry0794
  e795 : Entry0795
  e796 : Entry0796
  e797 : Entry0797
  e798 : Entry0798
  e799 : Entry0799
  e800 : Entry0800
  e801 : Entry0801
  e802 : Entry0802
  e803 : Entry0803
  e804 : Entry0804
  e805 : Entry0805
  e806 : Entry0806

set_option maxHeartbeats 8000000 in
/-- (Q7) for a 4-cell with `y₂ < 2h₋`. -/
theorem q7_core (hZ : EntriesZT) (hG : EntriesGLF) {y1 y2 y3 y4 y5 y6 : ℝ} (hc : Cell4 y1 y2 y3 y4 y5 y6)
    (q2 : y2 < 2 * hm) : a5 + b5 * dih1 y1 y2 y3 y4 y5 y6 < g4 y1 y2 y3 y4 y5 y6 := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := cell4_nonneg hc
  have s1 := Real.sqrt_sq n1
  have s2 := Real.sqrt_sq n2
  have s3 := Real.sqrt_sq n3
  have s4 := Real.sqrt_sq n4
  have s5 := Real.sqrt_sq n5
  have s6 := Real.sqrt_sq n6
  have hR := hc.rad_lt
  have c1 := hc.crit.1
  have c2 := hc.crit.2
  have lw2 := lt252_of_lthm q2
  rw [show a5 = 0.0560305 from rfl, show b5 = -0.0445813 from rfl]
  unfold dih1
  rcases le_total y1 (2 * 1.26) with L1 | H1
  · -- y₁ below 2.52
    rcases lt_or_ge y3 (2 * hm) with S3 | T3
    · -- y3 < 2h₋
      rcases lt_or_ge y4 (2 * hm) with S4 | T4
      · -- y4 < 2h₋
        rcases lt_or_ge y5 (2 * hm) with S5 | T5
        · -- y5 < 2h₋
          rcases lt_or_ge y6 (2 * hm) with S6 | T6
          · -- y6 < 2h₋
            have H := hZ.e645 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
            have hb := g4_ge_zt hG hc q2 false false false false S3 S4 S5 S6
            norm_num [bI, mI] at hb
            rw [gamma4_eq] at hb
            rcases H with H | H
            · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
              rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
              simp only [e8] at H
              linarith
            · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · -- y6 ∈ [2h₋, 2.52]
              have H := hZ.e647 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
              have hb := g4_ge_zt hG hc q2 false false false true S3 S4 S5 T6
              norm_num [bI, mI] at hb
              rw [gamma4_eq] at hb
              rcases H with H | H
              · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
                rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                simp only [e8p] at H
                linarith
              · exact absurd H (rad_contra hR)
            · -- y6 > 2.52
              have H := hZ.e648 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
              have hb := g4_ge_zt hG hc q2 false false false true S3 S4 S5 T6
              norm_num [bI, mI] at hb
              rw [gamma4_eq] at hb
              rw [cf_high H6] at hb
              rcases H with H | H
              · simp only [unit6, s1, s2, s3, s4, s5] at H
                rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5)] at H
                simp only [e4, e8p] at H
                linarith
              · exact absurd H (rad_contra hR)
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · -- y5 ∈ [2h₋, 2.52]
            rcases lt_or_ge y6 (2 * hm) with S6 | T6
            · -- y6 < 2h₋
              have H := hZ.e651 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
              have hb := g4_ge_zt hG hc q2 false false true false S3 S4 T5 S6
              norm_num [bI, mI] at hb
              rw [gamma4_eq] at hb
              rcases H with H | H
              · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
                rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4), ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                simp only [e8p] at H
                linarith
              · exact absurd H (rad_contra hR)
            · rcases le_total y6 (2 * 1.26) with L6 | H6
              · -- y6 ∈ [2h₋, 2.52]
                have H := hZ.e655 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                have hb := g4_ge_zt hG hc q2 false false true true S3 S4 T5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4), ← cf_low L5, ← cf_low L6] at H
                  simp only [e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · -- y6 > 2.52
                have H := hZ.e656 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                have hb := g4_ge_zt hG hc q2 false false true true S3 S4 T5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H6] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s4, s5] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4), ← cf_low L5] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
          · -- y5 > 2.52
            rcases lt_or_ge y6 (2 * hm) with S6 | T6
            · -- y6 < 2h₋
              have H := hZ.e652 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
              have hb := g4_ge_zt hG hc q2 false false true false S3 S4 T5 S6
              norm_num [bI, mI] at hb
              rw [gamma4_eq] at hb
              rw [cf_high H5] at hb
              rcases H with H | H
              · simp only [unit6, s1, s2, s3, s4, s6] at H
                rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S6)] at H
                simp only [e4, e8p] at H
                linarith
              · exact absurd H (rad_contra hR)
            · rcases le_total y6 (2 * 1.26) with L6 | H6
              · -- y6 ∈ [2h₋, 2.52]
                have H := hZ.e657 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                have hb := g4_ge_zt hG hc q2 false false true true S3 S4 T5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H5] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s4, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4), ← cf_low L6] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · -- y6 > 2.52
                have H := hZ.e658 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                have hb := g4_ge_zt hG hc q2 false false true true S3 S4 T5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H5, cf_high H6] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s4] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
      · rcases le_total y4 (2 * 1.26) with L4 | H4
        · -- y4 ∈ [2h₋, 2.52]
          rcases lt_or_ge y5 (2 * hm) with S5 | T5
          · -- y5 < 2h₋
            rcases lt_or_ge y6 (2 * hm) with S6 | T6
            · -- y6 < 2h₋
              have H := hZ.e663 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
              have hb := g4_ge_zt hG hc q2 false true false false S3 T4 S5 S6
              norm_num [bI, mI] at hb
              rw [gamma4_eq] at hb
              rcases H with H | H
              · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
                rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4, ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
                simp only [e8p] at H
                linarith
              · exact absurd H (rad_contra hR)
            · rcases le_total y6 (2 * 1.26) with L6 | H6
              · -- y6 ∈ [2h₋, 2.52]
                have H := hZ.e667 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                have hb := g4_ge_zt hG hc q2 false true false true S3 T4 S5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4, ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                  simp only [e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · -- y6 > 2.52
                have H := hZ.e668 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                have hb := g4_ge_zt hG hc q2 false true false true S3 T4 S5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H6] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s4, s5] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4, ← cf_low (lt252_of_lthm S5)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
          · rcases le_total y5 (2 * 1.26) with L5 | H5
            · -- y5 ∈ [2h₋, 2.52]
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e675 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 false true true false S3 T4 T5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4, ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e683 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 false true true true S3 T4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4, ← cf_low L5, ← cf_low L6] at H
                    simp only [e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e684 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 false true true true S3 T4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s4, s5] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4, ← cf_low L5] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
            · -- y5 > 2.52
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e676 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 false true true false S3 T4 T5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H5] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s4, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4, ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e691 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 false true true true S3 T4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H5] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s4, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4, ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e692 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 false true true true S3 T4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H5, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s4] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
        · -- y4 > 2.52
          rcases lt_or_ge y5 (2 * hm) with S5 | T5
          · -- y5 < 2h₋
            rcases lt_or_ge y6 (2 * hm) with S6 | T6
            · -- y6 < 2h₋
              have H := hZ.e664 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
              have hb := g4_ge_zt hG hc q2 false true false false S3 T4 S5 S6
              norm_num [bI, mI] at hb
              rw [gamma4_eq] at hb
              rw [cf_high H4] at hb
              rcases H with H | H
              · simp only [unit6, s1, s2, s3, s5, s6] at H
                rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
                simp only [e4, e8p] at H
                linarith
              · exact absurd H (rad_contra hR)
            · rcases le_total y6 (2 * 1.26) with L6 | H6
              · -- y6 ∈ [2h₋, 2.52]
                have H := hZ.e669 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                have hb := g4_ge_zt hG hc q2 false true false true S3 T4 S5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H4] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s5, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · -- y6 > 2.52
                have H := hZ.e670 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                have hb := g4_ge_zt hG hc q2 false true false true S3 T4 S5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H4, cf_high H6] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s5] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S5)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
          · rcases le_total y5 (2 * 1.26) with L5 | H5
            · -- y5 ∈ [2h₋, 2.52]
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e677 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 false true true false S3 T4 T5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H4] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s5, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e693 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 false true true true S3 T4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H4] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s5, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L5, ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e694 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 false true true true S3 T4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H4, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s5] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L5] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
            · -- y5 > 2.52
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e678 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 false true true false S3 T4 T5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H4, cf_high H5] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e695 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 false true true true S3 T4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H4, cf_high H5] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e696 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 false true true true S3 T4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H4, cf_high H5, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S3)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
    · rcases le_total y3 (2 * 1.26) with L3 | H3
      · -- y3 ∈ [2h₋, 2.52]
        rcases lt_or_ge y4 (2 * hm) with S4 | T4
        · -- y4 < 2h₋
          rcases lt_or_ge y5 (2 * hm) with S5 | T5
          · -- y5 < 2h₋
            rcases lt_or_ge y6 (2 * hm) with S6 | T6
            · -- y6 < 2h₋
              have H := hZ.e699 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
              have hb := g4_ge_zt hG hc q2 true false false false T3 S4 S5 S6
              norm_num [bI, mI] at hb
              rw [gamma4_eq] at hb
              rcases H with H | H
              · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
                rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
                simp only [e8p] at H
                linarith
              · exact absurd H (rad_contra hR)
            · rcases le_total y6 (2 * 1.26) with L6 | H6
              · -- y6 ∈ [2h₋, 2.52]
                have H := hZ.e703 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                have hb := g4_ge_zt hG hc q2 true false false true T3 S4 S5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                  simp only [e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · -- y6 > 2.52
                have H := hZ.e704 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                have hb := g4_ge_zt hG hc q2 true false false true T3 S4 S5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H6] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s4, s5] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
          · rcases le_total y5 (2 * 1.26) with L5 | H5
            · -- y5 ∈ [2h₋, 2.52]
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e711 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 true false true false T3 S4 T5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e719 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 true false true true T3 S4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low L5, ← cf_low L6] at H
                    simp only [e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e720 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 true false true true T3 S4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s4, s5] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low L5] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
            · -- y5 > 2.52
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e712 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 true false true false T3 S4 T5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H5] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s4, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e727 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 true false true true T3 S4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H5] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s4, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e728 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 true false true true T3 S4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H5, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s4] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
        · rcases le_total y4 (2 * 1.26) with L4 | H4
          · -- y4 ∈ [2h₋, 2.52]
            rcases lt_or_ge y5 (2 * hm) with S5 | T5
            · -- y5 < 2h₋
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e735 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 true true false false T3 T4 S5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e743 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 true true false true T3 T4 S5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                    simp only [e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e744 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 true true false true T3 T4 S5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s4, s5] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low (lt252_of_lthm S5)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
            · rcases le_total y5 (2 * 1.26) with L5 | H5
              · -- y5 ∈ [2h₋, 2.52]
                rcases lt_or_ge y6 (2 * hm) with S6 | T6
                · -- y6 < 2h₋
                  have H := hZ.e759 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                  have hb := g4_ge_zt hG hc q2 true true true false T3 T4 T5 S6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                    simp only [e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · rcases le_total y6 (2 * 1.26) with L6 | H6
                  · -- y6 ∈ [2h₋, 2.52]
                    have H := hZ.e775 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rcases H with H | H
                    · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
                      rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low L5, ← cf_low L6] at H
                      simp only [e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
                  · -- y6 > 2.52
                    have H := hZ.e776 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H6] at hb
                    rcases H with H | H
                    · simp only [unit6, s1, s2, s3, s4, s5] at H
                      rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low L5] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
              · -- y5 > 2.52
                rcases lt_or_ge y6 (2 * hm) with S6 | T6
                · -- y6 < 2h₋
                  have H := hZ.e760 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                  have hb := g4_ge_zt hG hc q2 true true true false T3 T4 T5 S6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H5] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s4, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low (lt252_of_lthm S6)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · rcases le_total y6 (2 * 1.26) with L6 | H6
                  · -- y6 ∈ [2h₋, 2.52]
                    have H := hZ.e787 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H5] at hb
                    rcases H with H | H
                    · simp only [unit6, s1, s2, s3, s4, s6] at H
                      rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low L6] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
                  · -- y6 > 2.52
                    have H := hZ.e798 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H5, cf_high H6] at hb
                    rcases H with H | H
                    · simp only [unit6, s1, s2, s3, s4] at H
                      rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low L4] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
          · -- y4 > 2.52
            rcases lt_or_ge y5 (2 * hm) with S5 | T5
            · -- y5 < 2h₋
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e736 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 true true false false T3 T4 S5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H4] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s3, s5, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e751 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 true true false true T3 T4 S5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H4] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s5, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e752 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 true true false true T3 T4 S5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H4, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s5] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S5)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
            · rcases le_total y5 (2 * 1.26) with L5 | H5
              · -- y5 ∈ [2h₋, 2.52]
                rcases lt_or_ge y6 (2 * hm) with S6 | T6
                · -- y6 < 2h₋
                  have H := hZ.e767 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                  have hb := g4_ge_zt hG hc q2 true true true false T3 T4 T5 S6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H4] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s5, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · rcases le_total y6 (2 * 1.26) with L6 | H6
                  · -- y6 ∈ [2h₋, 2.52]
                    have H := hZ.e801 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H4] at hb
                    rcases H with H | H
                    · simp only [unit6, s1, s2, s3, s5, s6] at H
                      rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low L5, ← cf_low L6] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
                  · -- y6 > 2.52
                    have H := hZ.e802 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H4, cf_high H6] at hb
                    rcases H with H | H
                    · simp only [unit6, s1, s2, s3, s5] at H
                      rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low L5] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
              · -- y5 > 2.52
                rcases lt_or_ge y6 (2 * hm) with S6 | T6
                · -- y6 < 2h₋
                  have H := hZ.e768 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                  have hb := g4_ge_zt hG hc q2 true true true false T3 T4 T5 S6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H4, cf_high H5] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s3, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S6)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · rcases le_total y6 (2 * 1.26) with L6 | H6
                  · -- y6 ∈ [2h₋, 2.52]
                    have H := hZ.e803 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H4, cf_high H5] at hb
                    rcases H with H | H
                    · simp only [unit6, s1, s2, s3, s6] at H
                      rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low L6] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
                  · -- y6 > 2.52
                    have H := hZ.e804 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H4, cf_high H5, cf_high H6] at hb
                    rcases H with H | H
                    · simp only [unit6, s1, s2, s3] at H
                      rw [← cf_low L1, ← cf_low lw2, ← cf_low L3] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
      · -- y3 > 2.52
        rcases lt_or_ge y4 (2 * hm) with S4 | T4
        · -- y4 < 2h₋
          rcases lt_or_ge y5 (2 * hm) with S5 | T5
          · -- y5 < 2h₋
            rcases lt_or_ge y6 (2 * hm) with S6 | T6
            · -- y6 < 2h₋
              have H := hZ.e700 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
              have hb := g4_ge_zt hG hc q2 true false false false T3 S4 S5 S6
              norm_num [bI, mI] at hb
              rw [gamma4_eq] at hb
              rw [cf_high H3] at hb
              rcases H with H | H
              · simp only [unit6, s1, s2, s4, s5, s6] at H
                rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
                simp only [e4, e8p] at H
                linarith
              · exact absurd H (rad_contra hR)
            · rcases le_total y6 (2 * 1.26) with L6 | H6
              · -- y6 ∈ [2h₋, 2.52]
                have H := hZ.e705 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                have hb := g4_ge_zt hG hc q2 true false false true T3 S4 S5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H3] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s4, s5, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · -- y6 > 2.52
                have H := hZ.e706 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                have hb := g4_ge_zt hG hc q2 true false false true T3 S4 S5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H3, cf_high H6] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s4, s5] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
          · rcases le_total y5 (2 * 1.26) with L5 | H5
            · -- y5 ∈ [2h₋, 2.52]
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e713 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 true false true false T3 S4 T5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H3] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s4, s5, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e729 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 true false true true T3 S4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H3] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s4, s5, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low L5, ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e730 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 true false true true T3 S4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H3, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s4, s5] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low L5] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
            · -- y5 > 2.52
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e714 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 true false true false T3 S4 T5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H3, cf_high H5] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s4, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e731 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 true false true true T3 S4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H3, cf_high H5] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s4, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e732 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 true false true true T3 S4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H3, cf_high H5, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s4] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S4)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
        · rcases le_total y4 (2 * 1.26) with L4 | H4
          · -- y4 ∈ [2h₋, 2.52]
            rcases lt_or_ge y5 (2 * hm) with S5 | T5
            · -- y5 < 2h₋
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e737 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 true true false false T3 T4 S5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H3] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s4, s5, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low L4, ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e753 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 true true false true T3 T4 S5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H3] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s4, s5, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low L4, ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e754 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 true true false true T3 T4 S5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H3, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s4, s5] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low L4, ← cf_low (lt252_of_lthm S5)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
            · rcases le_total y5 (2 * 1.26) with L5 | H5
              · -- y5 ∈ [2h₋, 2.52]
                rcases lt_or_ge y6 (2 * hm) with S6 | T6
                · -- y6 < 2h₋
                  have H := hZ.e769 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                  have hb := g4_ge_zt hG hc q2 true true true false T3 T4 T5 S6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H3] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s4, s5, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low L4, ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · rcases le_total y6 (2 * 1.26) with L6 | H6
                  · -- y6 ∈ [2h₋, 2.52]
                    have H := hZ.e805 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H3] at hb
                    rcases H with H | H
                    · simp only [unit6, s1, s2, s4, s5, s6] at H
                      rw [← cf_low L1, ← cf_low lw2, ← cf_low L4, ← cf_low L5, ← cf_low L6] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
                  · -- y6 > 2.52
                    have H := hZ.e806 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H3, cf_high H6] at hb
                    rcases H with H | H
                    · simp only [unit6, s1, s2, s4, s5] at H
                      rw [← cf_low L1, ← cf_low lw2, ← cf_low L4, ← cf_low L5] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
              · -- y5 > 2.52
                rcases lt_or_ge y6 (2 * hm) with S6 | T6
                · -- y6 < 2h₋
                  have H := hZ.e770 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                  have hb := g4_ge_zt hG hc q2 true true true false T3 T4 T5 S6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H3, cf_high H5] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s4, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low L4, ← cf_low (lt252_of_lthm S6)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · rcases le_total y6 (2 * 1.26) with L6 | H6
                  · -- y6 ∈ [2h₋, 2.52]
                    have H := hZ.e777 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H3, cf_high H5] at hb
                    rcases H with H | H
                    · simp only [unit6, s1, s2, s4, s6] at H
                      rw [← cf_low L1, ← cf_low lw2, ← cf_low L4, ← cf_low L6] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
                  · -- y6 > 2.52
                    have H := hZ.e778 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H3, cf_high H5, cf_high H6] at hb
                    rcases H with H | H
                    · simp only [unit6, s1, s2, s4] at H
                      rw [← cf_low L1, ← cf_low lw2, ← cf_low L4] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
          · -- y4 > 2.52
            rcases lt_or_ge y5 (2 * hm) with S5 | T5
            · -- y5 < 2h₋
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e738 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 true true false false T3 T4 S5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H3, cf_high H4] at hb
                rcases H with H | H
                · simp only [unit6, s1, s2, s5, s6] at H
                  rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e755 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 true true false true T3 T4 S5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H3, cf_high H4] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s5, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e756 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 true true false true T3 T4 S5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H3, cf_high H4, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s5] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S5)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
            · rcases le_total y5 (2 * 1.26) with L5 | H5
              · -- y5 ∈ [2h₋, 2.52]
                rcases lt_or_ge y6 (2 * hm) with S6 | T6
                · -- y6 < 2h₋
                  have H := hZ.e771 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                  have hb := g4_ge_zt hG hc q2 true true true false T3 T4 T5 S6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H3, cf_high H4] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s5, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · rcases le_total y6 (2 * 1.26) with L6 | H6
                  · -- y6 ∈ [2h₋, 2.52]
                    have H := hZ.e779 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H3, cf_high H4] at hb
                    rcases H with H | H
                    · simp only [unit6, s1, s2, s5, s6] at H
                      rw [← cf_low L1, ← cf_low lw2, ← cf_low L5, ← cf_low L6] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
                  · -- y6 > 2.52
                    have H := hZ.e780 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H3, cf_high H4, cf_high H6] at hb
                    rcases H with H | H
                    · simp only [unit6, s1, s2, s5] at H
                      rw [← cf_low L1, ← cf_low lw2, ← cf_low L5] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
              · -- y5 > 2.52
                rcases lt_or_ge y6 (2 * hm) with S6 | T6
                · -- y6 < 2h₋
                  have H := hZ.e772 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                  have hb := g4_ge_zt hG hc q2 true true true false T3 T4 T5 S6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H3, cf_high H4, cf_high H5] at hb
                  rcases H with H | H
                  · simp only [unit6, s1, s2, s6] at H
                    rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S6)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · rcases le_total y6 (2 * 1.26) with L6 | H6
                  · -- y6 ∈ [2h₋, 2.52]
                    have H := hZ.e781 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H3, cf_high H4, cf_high H5] at hb
                    rcases H with H | H
                    · simp only [unit6, s1, s2, s6] at H
                      rw [← cf_low L1, ← cf_low lw2, ← cf_low L6] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
                  · -- y6 > 2.52
                    have H := hZ.e782 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H3, cf_high H4, cf_high H5, cf_high H6] at hb
                    rcases H with H | H
                    · simp only [unit6, s1, s2] at H
                      rw [← cf_low L1, ← cf_low lw2] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
  · -- y₁ above 2.52
    rcases lt_or_ge y3 (2 * hm) with S3 | T3
    · -- y3 < 2h₋
      rcases lt_or_ge y4 (2 * hm) with S4 | T4
      · -- y4 < 2h₋
        rcases lt_or_ge y5 (2 * hm) with S5 | T5
        · -- y5 < 2h₋
          rcases lt_or_ge y6 (2 * hm) with S6 | T6
          · -- y6 < 2h₋
            have H := hZ.e646 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
            have hb := g4_ge_zt hG hc q2 false false false false S3 S4 S5 S6
            norm_num [bI, mI] at hb
            rw [gamma4_eq] at hb
            rw [cf_high H1] at hb
            rcases H with H | H
            · simp only [unit6, s2, s3, s4, s5, s6] at H
              rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
              simp only [e4, e8] at H
              linarith
            · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · -- y6 ∈ [2h₋, 2.52]
              have H := hZ.e649 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
              have hb := g4_ge_zt hG hc q2 false false false true S3 S4 S5 T6
              norm_num [bI, mI] at hb
              rw [gamma4_eq] at hb
              rw [cf_high H1] at hb
              rcases H with H | H
              · simp only [unit6, s2, s3, s4, s5, s6] at H
                rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                simp only [e4, e8p] at H
                linarith
              · exact absurd H (rad_contra hR)
            · -- y6 > 2.52
              have H := hZ.e650 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
              have hb := g4_ge_zt hG hc q2 false false false true S3 S4 S5 T6
              norm_num [bI, mI] at hb
              rw [gamma4_eq] at hb
              rw [cf_high H1, cf_high H6] at hb
              rcases H with H | H
              · simp only [unit6, s2, s3, s4, s5] at H
                rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5)] at H
                simp only [e4, e8p] at H
                linarith
              · exact absurd H (rad_contra hR)
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · -- y5 ∈ [2h₋, 2.52]
            rcases lt_or_ge y6 (2 * hm) with S6 | T6
            · -- y6 < 2h₋
              have H := hZ.e653 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
              have hb := g4_ge_zt hG hc q2 false false true false S3 S4 T5 S6
              norm_num [bI, mI] at hb
              rw [gamma4_eq] at hb
              rw [cf_high H1] at hb
              rcases H with H | H
              · simp only [unit6, s2, s3, s4, s5, s6] at H
                rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4), ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                simp only [e4, e8p] at H
                linarith
              · exact absurd H (rad_contra hR)
            · rcases le_total y6 (2 * 1.26) with L6 | H6
              · -- y6 ∈ [2h₋, 2.52]
                have H := hZ.e659 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                have hb := g4_ge_zt hG hc q2 false false true true S3 S4 T5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s4, s5, s6] at H
                  rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4), ← cf_low L5, ← cf_low L6] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · -- y6 > 2.52
                have H := hZ.e660 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                have hb := g4_ge_zt hG hc q2 false false true true S3 S4 T5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H6] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s4, s5] at H
                  rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4), ← cf_low L5] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
          · -- y5 > 2.52
            rcases lt_or_ge y6 (2 * hm) with S6 | T6
            · -- y6 < 2h₋
              have H := hZ.e654 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
              have hb := g4_ge_zt hG hc q2 false false true false S3 S4 T5 S6
              norm_num [bI, mI] at hb
              rw [gamma4_eq] at hb
              rw [cf_high H1, cf_high H5] at hb
              rcases H with H | H
              · simp only [unit6, s2, s3, s4, s6] at H
                rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S6)] at H
                simp only [e4, e8p] at H
                linarith
              · exact absurd H (rad_contra hR)
            · rcases le_total y6 (2 * 1.26) with L6 | H6
              · -- y6 ∈ [2h₋, 2.52]
                have H := hZ.e661 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                have hb := g4_ge_zt hG hc q2 false false true true S3 S4 T5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H5] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s4, s6] at H
                  rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4), ← cf_low L6] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · -- y6 > 2.52
                have H := hZ.e662 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                have hb := g4_ge_zt hG hc q2 false false true true S3 S4 T5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H5, cf_high H6] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s4] at H
                  rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S4)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
      · rcases le_total y4 (2 * 1.26) with L4 | H4
        · -- y4 ∈ [2h₋, 2.52]
          rcases lt_or_ge y5 (2 * hm) with S5 | T5
          · -- y5 < 2h₋
            rcases lt_or_ge y6 (2 * hm) with S6 | T6
            · -- y6 < 2h₋
              have H := hZ.e665 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
              have hb := g4_ge_zt hG hc q2 false true false false S3 T4 S5 S6
              norm_num [bI, mI] at hb
              rw [gamma4_eq] at hb
              rw [cf_high H1] at hb
              rcases H with H | H
              · simp only [unit6, s2, s3, s4, s5, s6] at H
                rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4, ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
                simp only [e4, e8p] at H
                linarith
              · exact absurd H (rad_contra hR)
            · rcases le_total y6 (2 * 1.26) with L6 | H6
              · -- y6 ∈ [2h₋, 2.52]
                have H := hZ.e671 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                have hb := g4_ge_zt hG hc q2 false true false true S3 T4 S5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s4, s5, s6] at H
                  rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4, ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · -- y6 > 2.52
                have H := hZ.e672 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                have hb := g4_ge_zt hG hc q2 false true false true S3 T4 S5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H6] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s4, s5] at H
                  rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4, ← cf_low (lt252_of_lthm S5)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
          · rcases le_total y5 (2 * 1.26) with L5 | H5
            · -- y5 ∈ [2h₋, 2.52]
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e679 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 false true true false S3 T4 T5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s4, s5, s6] at H
                  rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4, ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e697 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 false true true true S3 T4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s4, s5, s6] at H
                    rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4, ← cf_low L5, ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e698 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 false true true true S3 T4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s4, s5] at H
                    rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4, ← cf_low L5] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
            · -- y5 > 2.52
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e680 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 false true true false S3 T4 T5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H5] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s4, s6] at H
                  rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4, ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e685 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 false true true true S3 T4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H5] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s4, s6] at H
                    rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4, ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e686 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 false true true true S3 T4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H5, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s4] at H
                    rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L4] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
        · -- y4 > 2.52
          rcases lt_or_ge y5 (2 * hm) with S5 | T5
          · -- y5 < 2h₋
            rcases lt_or_ge y6 (2 * hm) with S6 | T6
            · -- y6 < 2h₋
              have H := hZ.e666 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
              have hb := g4_ge_zt hG hc q2 false true false false S3 T4 S5 S6
              norm_num [bI, mI] at hb
              rw [gamma4_eq] at hb
              rw [cf_high H1, cf_high H4] at hb
              rcases H with H | H
              · simp only [unit6, s2, s3, s5, s6] at H
                rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
                simp only [e4, e8p] at H
                linarith
              · exact absurd H (rad_contra hR)
            · rcases le_total y6 (2 * 1.26) with L6 | H6
              · -- y6 ∈ [2h₋, 2.52]
                have H := hZ.e673 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                have hb := g4_ge_zt hG hc q2 false true false true S3 T4 S5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H4] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s5, s6] at H
                  rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · -- y6 > 2.52
                have H := hZ.e674 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                have hb := g4_ge_zt hG hc q2 false true false true S3 T4 S5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H4, cf_high H6] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s5] at H
                  rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S5)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
          · rcases le_total y5 (2 * 1.26) with L5 | H5
            · -- y5 ∈ [2h₋, 2.52]
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e681 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 false true true false S3 T4 T5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H4] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s5, s6] at H
                  rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e687 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 false true true true S3 T4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H4] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s5, s6] at H
                    rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L5, ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e688 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 false true true true S3 T4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H4, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s5] at H
                    rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L5] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
            · -- y5 > 2.52
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e682 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 false true true false S3 T4 T5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H4, cf_high H5] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s6] at H
                  rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e689 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 false true true true S3 T4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H4, cf_high H5] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s6] at H
                    rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3), ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e690 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo4 hc.lo3, bx_hihm n3 S3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 false true true true S3 T4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H4, cf_high H5, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3] at H
                    rw [← cf_low lw2, ← cf_low (lt252_of_lthm S3)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
    · rcases le_total y3 (2 * 1.26) with L3 | H3
      · -- y3 ∈ [2h₋, 2.52]
        rcases lt_or_ge y4 (2 * hm) with S4 | T4
        · -- y4 < 2h₋
          rcases lt_or_ge y5 (2 * hm) with S5 | T5
          · -- y5 < 2h₋
            rcases lt_or_ge y6 (2 * hm) with S6 | T6
            · -- y6 < 2h₋
              have H := hZ.e701 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
              have hb := g4_ge_zt hG hc q2 true false false false T3 S4 S5 S6
              norm_num [bI, mI] at hb
              rw [gamma4_eq] at hb
              rw [cf_high H1] at hb
              rcases H with H | H
              · simp only [unit6, s2, s3, s4, s5, s6] at H
                rw [← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
                simp only [e4, e8p] at H
                linarith
              · exact absurd H (rad_contra hR)
            · rcases le_total y6 (2 * 1.26) with L6 | H6
              · -- y6 ∈ [2h₋, 2.52]
                have H := hZ.e707 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                have hb := g4_ge_zt hG hc q2 true false false true T3 S4 S5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s4, s5, s6] at H
                  rw [← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · -- y6 > 2.52
                have H := hZ.e708 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                have hb := g4_ge_zt hG hc q2 true false false true T3 S4 S5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H6] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s4, s5] at H
                  rw [← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
          · rcases le_total y5 (2 * 1.26) with L5 | H5
            · -- y5 ∈ [2h₋, 2.52]
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e715 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 true false true false T3 S4 T5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s4, s5, s6] at H
                  rw [← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e733 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 true false true true T3 S4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s4, s5, s6] at H
                    rw [← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low L5, ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e734 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 true false true true T3 S4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s4, s5] at H
                    rw [← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low L5] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
            · -- y5 > 2.52
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e716 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 true false true false T3 S4 T5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H5] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s4, s6] at H
                  rw [← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e721 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 true false true true T3 S4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H5] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s4, s6] at H
                    rw [← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e722 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 true false true true T3 S4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H5, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s4] at H
                    rw [← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
        · rcases le_total y4 (2 * 1.26) with L4 | H4
          · -- y4 ∈ [2h₋, 2.52]
            rcases lt_or_ge y5 (2 * hm) with S5 | T5
            · -- y5 < 2h₋
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e739 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 true true false false T3 T4 S5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s4, s5, s6] at H
                  rw [← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e757 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 true true false true T3 T4 S5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s4, s5, s6] at H
                    rw [← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e758 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 true true false true T3 T4 S5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s4, s5] at H
                    rw [← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low (lt252_of_lthm S5)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
            · rcases le_total y5 (2 * 1.26) with L5 | H5
              · -- y5 ∈ [2h₋, 2.52]
                rcases lt_or_ge y6 (2 * hm) with S6 | T6
                · -- y6 < 2h₋
                  have H := hZ.e773 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                  have hb := g4_ge_zt hG hc q2 true true true false T3 T4 T5 S6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s4, s5, s6] at H
                    rw [← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · rcases le_total y6 (2 * 1.26) with L6 | H6
                  · -- y6 ∈ [2h₋, 2.52]
                    have H := hZ.e783 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H1] at hb
                    rcases H with H | H
                    · simp only [unit6, s2, s3, s4, s5, s6] at H
                      rw [← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low L5, ← cf_low L6] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
                  · -- y6 > 2.52
                    have H := hZ.e784 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H1, cf_high H6] at hb
                    rcases H with H | H
                    · simp only [unit6, s2, s3, s4, s5] at H
                      rw [← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low L5] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
              · -- y5 > 2.52
                rcases lt_or_ge y6 (2 * hm) with S6 | T6
                · -- y6 < 2h₋
                  have H := hZ.e774 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                  have hb := g4_ge_zt hG hc q2 true true true false T3 T4 T5 S6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H5] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s4, s6] at H
                    rw [← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low (lt252_of_lthm S6)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · rcases le_total y6 (2 * 1.26) with L6 | H6
                  · -- y6 ∈ [2h₋, 2.52]
                    have H := hZ.e785 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H1, cf_high H5] at hb
                    rcases H with H | H
                    · simp only [unit6, s2, s3, s4, s6] at H
                      rw [← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low L6] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
                  · -- y6 > 2.52
                    have H := hZ.e786 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H1, cf_high H5, cf_high H6] at hb
                    rcases H with H | H
                    · simp only [unit6, s2, s3, s4] at H
                      rw [← cf_low lw2, ← cf_low L3, ← cf_low L4] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
          · -- y4 > 2.52
            rcases lt_or_ge y5 (2 * hm) with S5 | T5
            · -- y5 < 2h₋
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e740 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 true true false false T3 T4 S5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H4] at hb
                rcases H with H | H
                · simp only [unit6, s2, s3, s5, s6] at H
                  rw [← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e745 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 true true false true T3 T4 S5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H4] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s5, s6] at H
                    rw [← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e746 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 true true false true T3 T4 S5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H4, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s5] at H
                    rw [← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S5)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
            · rcases le_total y5 (2 * 1.26) with L5 | H5
              · -- y5 ∈ [2h₋, 2.52]
                rcases lt_or_ge y6 (2 * hm) with S6 | T6
                · -- y6 < 2h₋
                  have H := hZ.e761 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                  have hb := g4_ge_zt hG hc q2 true true true false T3 T4 T5 S6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H4] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s5, s6] at H
                    rw [← cf_low lw2, ← cf_low L3, ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · rcases le_total y6 (2 * 1.26) with L6 | H6
                  · -- y6 ∈ [2h₋, 2.52]
                    have H := hZ.e788 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H1, cf_high H4] at hb
                    rcases H with H | H
                    · simp only [unit6, s2, s3, s5, s6] at H
                      rw [← cf_low lw2, ← cf_low L3, ← cf_low L5, ← cf_low L6] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
                  · -- y6 > 2.52
                    have H := hZ.e789 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H1, cf_high H4, cf_high H6] at hb
                    rcases H with H | H
                    · simp only [unit6, s2, s3, s5] at H
                      rw [← cf_low lw2, ← cf_low L3, ← cf_low L5] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
              · -- y5 > 2.52
                rcases lt_or_ge y6 (2 * hm) with S6 | T6
                · -- y6 < 2h₋
                  have H := hZ.e762 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                  have hb := g4_ge_zt hG hc q2 true true true false T3 T4 T5 S6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H4, cf_high H5] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s3, s6] at H
                    rw [← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S6)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · rcases le_total y6 (2 * 1.26) with L6 | H6
                  · -- y6 ∈ [2h₋, 2.52]
                    have H := hZ.e790 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H1, cf_high H4, cf_high H5] at hb
                    rcases H with H | H
                    · simp only [unit6, s2, s3, s6] at H
                      rw [← cf_low lw2, ← cf_low L3, ← cf_low L6] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
                  · -- y6 > 2.52
                    have H := hZ.e791 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm T3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H1, cf_high H4, cf_high H5, cf_high H6] at hb
                    rcases H with H | H
                    · simp only [unit6, s2, s3] at H
                      rw [← cf_low lw2, ← cf_low L3] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
      · -- y3 > 2.52
        rcases lt_or_ge y4 (2 * hm) with S4 | T4
        · -- y4 < 2h₋
          rcases lt_or_ge y5 (2 * hm) with S5 | T5
          · -- y5 < 2h₋
            rcases lt_or_ge y6 (2 * hm) with S6 | T6
            · -- y6 < 2h₋
              have H := hZ.e702 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
              have hb := g4_ge_zt hG hc q2 true false false false T3 S4 S5 S6
              norm_num [bI, mI] at hb
              rw [gamma4_eq] at hb
              rw [cf_high H1, cf_high H3] at hb
              rcases H with H | H
              · simp only [unit6, s2, s4, s5, s6] at H
                rw [← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
                simp only [e4, e8p] at H
                linarith
              · exact absurd H (rad_contra hR)
            · rcases le_total y6 (2 * 1.26) with L6 | H6
              · -- y6 ∈ [2h₋, 2.52]
                have H := hZ.e709 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                have hb := g4_ge_zt hG hc q2 true false false true T3 S4 S5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H3] at hb
                rcases H with H | H
                · simp only [unit6, s2, s4, s5, s6] at H
                  rw [← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · -- y6 > 2.52
                have H := hZ.e710 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                have hb := g4_ge_zt hG hc q2 true false false true T3 S4 S5 T6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H3, cf_high H6] at hb
                rcases H with H | H
                · simp only [unit6, s2, s4, s5] at H
                  rw [← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S5)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
          · rcases le_total y5 (2 * 1.26) with L5 | H5
            · -- y5 ∈ [2h₋, 2.52]
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e717 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 true false true false T3 S4 T5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H3] at hb
                rcases H with H | H
                · simp only [unit6, s2, s4, s5, s6] at H
                  rw [← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e723 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 true false true true T3 S4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H3] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s4, s5, s6] at H
                    rw [← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low L5, ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e724 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 true false true true T3 S4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H3, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s4, s5] at H
                    rw [← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low L5] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
            · -- y5 > 2.52
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e718 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 true false true false T3 S4 T5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H3, cf_high H5] at hb
                rcases H with H | H
                · simp only [unit6, s2, s4, s6] at H
                  rw [← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e725 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 true false true true T3 S4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H3, cf_high H5] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s4, s6] at H
                    rw [← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e726 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 true false true true T3 S4 T5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H3, cf_high H5, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s4] at H
                    rw [← cf_low lw2, ← cf_low (lt252_of_lthm S4)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
        · rcases le_total y4 (2 * 1.26) with L4 | H4
          · -- y4 ∈ [2h₋, 2.52]
            rcases lt_or_ge y5 (2 * hm) with S5 | T5
            · -- y5 < 2h₋
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e741 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 true true false false T3 T4 S5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H3] at hb
                rcases H with H | H
                · simp only [unit6, s2, s4, s5, s6] at H
                  rw [← cf_low lw2, ← cf_low L4, ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e747 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 true true false true T3 T4 S5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H3] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s4, s5, s6] at H
                    rw [← cf_low lw2, ← cf_low L4, ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e748 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 true true false true T3 T4 S5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H3, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s4, s5] at H
                    rw [← cf_low lw2, ← cf_low L4, ← cf_low (lt252_of_lthm S5)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
            · rcases le_total y5 (2 * 1.26) with L5 | H5
              · -- y5 ∈ [2h₋, 2.52]
                rcases lt_or_ge y6 (2 * hm) with S6 | T6
                · -- y6 < 2h₋
                  have H := hZ.e763 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                  have hb := g4_ge_zt hG hc q2 true true true false T3 T4 T5 S6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H3] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s4, s5, s6] at H
                    rw [← cf_low lw2, ← cf_low L4, ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · rcases le_total y6 (2 * 1.26) with L6 | H6
                  · -- y6 ∈ [2h₋, 2.52]
                    have H := hZ.e792 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H1, cf_high H3] at hb
                    rcases H with H | H
                    · simp only [unit6, s2, s4, s5, s6] at H
                      rw [← cf_low lw2, ← cf_low L4, ← cf_low L5, ← cf_low L6] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
                  · -- y6 > 2.52
                    have H := hZ.e793 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H1, cf_high H3, cf_high H6] at hb
                    rcases H with H | H
                    · simp only [unit6, s2, s4, s5] at H
                      rw [← cf_low lw2, ← cf_low L4, ← cf_low L5] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
              · -- y5 > 2.52
                rcases lt_or_ge y6 (2 * hm) with S6 | T6
                · -- y6 < 2h₋
                  have H := hZ.e764 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                  have hb := g4_ge_zt hG hc q2 true true true false T3 T4 T5 S6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H3, cf_high H5] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s4, s6] at H
                    rw [← cf_low lw2, ← cf_low L4, ← cf_low (lt252_of_lthm S6)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · rcases le_total y6 (2 * 1.26) with L6 | H6
                  · -- y6 ∈ [2h₋, 2.52]
                    have H := hZ.e794 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H1, cf_high H3, cf_high H5] at hb
                    rcases H with H | H
                    · simp only [unit6, s2, s4, s6] at H
                      rw [← cf_low lw2, ← cf_low L4, ← cf_low L6] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
                  · -- y6 > 2.52
                    have H := hZ.e795 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H1, cf_high H3, cf_high H5, cf_high H6] at hb
                    rcases H with H | H
                    · simp only [unit6, s2, s4] at H
                      rw [← cf_low lw2, ← cf_low L4] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
          · -- y4 > 2.52
            rcases lt_or_ge y5 (2 * hm) with S5 | T5
            · -- y5 < 2h₋
              rcases lt_or_ge y6 (2 * hm) with S6 | T6
              · -- y6 < 2h₋
                have H := hZ.e742 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                have hb := g4_ge_zt hG hc q2 true true false false T3 T4 S5 S6
                norm_num [bI, mI] at hb
                rw [gamma4_eq] at hb
                rw [cf_high H1, cf_high H3, cf_high H4] at hb
                rcases H with H | H
                · simp only [unit6, s2, s5, s6] at H
                  rw [← cf_low lw2, ← cf_low (lt252_of_lthm S5), ← cf_low (lt252_of_lthm S6)] at H
                  simp only [e4, e8p] at H
                  linarith
                · exact absurd H (rad_contra hR)
              · rcases le_total y6 (2 * 1.26) with L6 | H6
                · -- y6 ∈ [2h₋, 2.52]
                  have H := hZ.e749 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                  have hb := g4_ge_zt hG hc q2 true true false true T3 T4 S5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H3, cf_high H4] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s5, s6] at H
                    rw [← cf_low lw2, ← cf_low (lt252_of_lthm S5), ← cf_low L6] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · -- y6 > 2.52
                  have H := hZ.e750 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 S5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                  have hb := g4_ge_zt hG hc q2 true true false true T3 T4 S5 T6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H3, cf_high H4, cf_high H6] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s5] at H
                    rw [← cf_low lw2, ← cf_low (lt252_of_lthm S5)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
            · rcases le_total y5 (2 * 1.26) with L5 | H5
              · -- y5 ∈ [2h₋, 2.52]
                rcases lt_or_ge y6 (2 * hm) with S6 | T6
                · -- y6 < 2h₋
                  have H := hZ.e765 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                  have hb := g4_ge_zt hG hc q2 true true true false T3 T4 T5 S6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H3, cf_high H4] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s5, s6] at H
                    rw [← cf_low lw2, ← cf_low L5, ← cf_low (lt252_of_lthm S6)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · rcases le_total y6 (2 * 1.26) with L6 | H6
                  · -- y6 ∈ [2h₋, 2.52]
                    have H := hZ.e796 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H1, cf_high H3, cf_high H4] at hb
                    rcases H with H | H
                    · simp only [unit6, s2, s5, s6] at H
                      rw [← cf_low lw2, ← cf_low L5, ← cf_low L6] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
                  · -- y6 > 2.52
                    have H := hZ.e797 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm T5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H1, cf_high H3, cf_high H4, cf_high H6] at hb
                    rcases H with H | H
                    · simp only [unit6, s2, s5] at H
                      rw [← cf_low lw2, ← cf_low L5] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
              · -- y5 > 2.52
                rcases lt_or_ge y6 (2 * hm) with S6 | T6
                · -- y6 < 2h₋
                  have H := hZ.e766 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 S6⟩
                  have hb := g4_ge_zt hG hc q2 true true true false T3 T4 T5 S6
                  norm_num [bI, mI] at hb
                  rw [gamma4_eq] at hb
                  rw [cf_high H1, cf_high H3, cf_high H4, cf_high H5] at hb
                  rcases H with H | H
                  · simp only [unit6, s2, s6] at H
                    rw [← cf_low lw2, ← cf_low (lt252_of_lthm S6)] at H
                    simp only [e4, e8p] at H
                    linarith
                  · exact absurd H (rad_contra hR)
                · rcases le_total y6 (2 * 1.26) with L6 | H6
                  · -- y6 ∈ [2h₋, 2.52]
                    have H := hZ.e799 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lohm T6, bx_hi252 n6 L6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H1, cf_high H3, cf_high H4, cf_high H5] at hb
                    rcases H with H | H
                    · simp only [unit6, s2, s6] at H
                      rw [← cf_low lw2, ← cf_low L6] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)
                  · -- y6 > 2.52
                    have H := hZ.e800 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo252 H5, bx_hi8 n5 hc.hi5⟩ ⟨bx_lo252 H6, bx_hi8 n6 hc.hi6⟩
                    have hb := g4_ge_zt hG hc q2 true true true true T3 T4 T5 T6
                    norm_num [bI, mI] at hb
                    rw [gamma4_eq] at hb
                    rw [cf_high H1, cf_high H3, cf_high H4, cf_high H5, cf_high H6] at hb
                    rcases H with H | H
                    · simp only [unit6, s2] at H
                      rw [← cf_low lw2] at H
                      simp only [e4, e8p] at H
                      linarith
                    · exact absurd H (rad_contra hR)

end Cells

end Kepler
