import RamseyIntervalCore

private def ramseyMidpoint23Paths0 : List (RamseyCell 22) := [
  ⟨(6007/8320), [(10,2), (16,5), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(7299/5120), [(6,1), (9,2), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(13263/6400), [(9,2), (11,3), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(13427/5120), [(5,1), (8,2), (4,1), (3,1), (2,1)]⟩,
  ⟨(20923/6400), [(8,2), (10,3), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(1591/384), [(12,4), (15,6), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(23987/5120), [(4,1), (9,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(51421/9600), [(7,2), (11,4), (14,6), (6,2), (2,1), (1,1)]⟩,
  ⟨(23111/3840), [(18,9), (19,10), (12,5), (8,3), (2,1), (5,2), (1,1)]⟩,
  ⟨(64771/9600), [(12,5), (6,2), (16,8), (17,9), (18,10), (11,5), (1,1)]⟩,
  ⟨(38979/5120), [(3,1), (18,10), (19,11), (11,5), (9,4), (15,8), (12,6), (4,2)]⟩,
  ⟨(12013/1408), [(14,7), (11,5), (15,8), (16,9), (17,10), (13,7), (6,3)]⟩
]
private theorem ramseyMidpoint23Paths0_checked :
    ramseyCellCheck 33 (383/640) (2483/320) (12013/1408) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint23Paths0 = true := by decide +kernel

private def ramseyMidpoint23Paths1 : List (RamseyCell 22) := [
  ⟨(53369/5760), [(3,1), (5,2), (2,1), (10,5), (14,8), (15,9), (16,10)]⟩,
  ⟨(108653/10880), [(7,3), (13,7), (14,8), (15,9), (16,10), (17,11), (9,5)]⟩,
  ⟨(76917/7040), [(10,5), (15,9), (11,6), (6,3), (12,7), (9,5), (13,8), (3,2)]⟩,
  ⟨(13519/1152), [(8,4), (12,7), (13,8), (14,9), (1,1), (3,2)]⟩,
  ⟨(24041/1920), [(12,7), (13,8), (14,9), (15,10), (7,4), (5,3), (8,5)]⟩,
  ⟨(15631/1152), [(4,2), (10,6), (7,4), (11,7), (12,8), (13,9), (14,10), (9,6)]⟩,
  ⟨(16259/1152), [(7,4), (12,8), (14,10), (9,6), (6,4)]⟩,
  ⟨(158991/10880), [(7,4), (12,8), (8,5), (3,2), (9,6), (10,7), (4,3)]⟩,
  ⟨(88189/5760), [(13,9), (8,5), (5,3), (9,6), (10,7), (11,8), (4,3)]⟩,
  ⟨(172013/10880), [(8,5), (9,6), (10,7), (11,8), (12,9), (4,3)]⟩,
  ⟨(95083/5760), [(9,6), (10,7), (6,4), (12,9), (7,5), (4,3), (8,6)]⟩,
  ⟨(37007/2176), [(10,7), (6,4), (1,1), (7,5), (8,6), (2,2)]⟩
]
private theorem ramseyMidpoint23Paths1_checked :
    ramseyCellCheck 33 (383/640) (2483/320) (37007/2176) (⟨0, by decide⟩ : Fin 22) (12013/1408)
      ramseyMidpoint23Paths1 = true := by decide +kernel

private def ramseyMidpoint23Paths2 : List (RamseyCell 22) := [
  ⟨(101977/5760), [(12,9), (6,4), (3,2), (7,5), (8,6), (9,7), (2,2)]⟩,
  ⟨(198057/10880), [(6,4), (7,5), (8,6), (9,7), (5,4)]⟩,
  ⟨(108871/5760), [(3,2), (7,5), (8,6), (4,3), (10,8), (5,4), (2,2)]⟩,
  ⟨(86109/4480), [(7,5), (15,13), (12,10), (5,4), (6,5)]⟩,
  ⟨(211079/10880), [(3,2), (9,7), (1,1), (5,4), (6,5)]⟩,
  ⟨(191491/9600), [(8,6), (11,9), (1,1), (5,4), (6,5), (7,6)]⟩,
  ⟨(222351/10880), [(9,7), (21,21), (4,3), (5,4), (6,5), (7,6)]⟩,
  ⟨(202981/9600), [(4,3), (5,4), (6,5), (7,6), (10,9)]⟩,
  ⟨(235373/10880), [(4,3), (5,4), (6,5), (12,11), (20,21), (3,3)]⟩,
  ⟨(27707/1280), [(15,14), (21,22), (13,12), (20,21), (16,16)]⟩,
  ⟨(267983/12160), [(4,3), (5,4), (6,5), (9,8), (16,16), (3,3)]⟩,
  ⟨(20413/896), [(5,4), (17,17), (11,10), (16,16), (19,20), (15,15), (3,3)]⟩
]
private theorem ramseyMidpoint23Paths2_checked :
    ramseyCellCheck 33 (383/640) (2483/320) (20413/896) (⟨0, by decide⟩ : Fin 22) (37007/2176)
      ramseyMidpoint23Paths2 = true := by decide +kernel

private def ramseyMidpoint23Paths3 : List (RamseyCell 22) := [
  ⟨(196087/8320), [(11,10), (19,20), (21,23), (15,15), (18,19), (2,2), (3,3), (4,4)]⟩,
  ⟨(295669/12160), [(15,15), (18,19), (20,22), (1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(126851/5120), [(17,18), (13,13), (16,17), (11,11), (9,9)]⟩,
  ⟨(277613/10880), [(1,1), (2,2), (3,3), (9,9), (17,19), (19,22), (21,25)]⟩,
  ⟨(132979/5120), [(12,12), (15,16), (10,10), (8,8), (13,14), (16,18)]⟩,
  ⟨(58127/2176), [(1,1), (2,2), (8,8), (16,18), (18,21), (15,17)]⟩,
  ⟨(157129/5760), [(10,10), (9,9), (7,7), (12,13), (15,17), (11,12), (14,16)]⟩,
  ⟨(89973/3200), [(8,8), (7,7), (15,17), (17,20), (11,12), (10,11), (9,10)]⟩,
  ⟨(203747/7040), [(7,7), (5,5), (14,16), (20,25), (10,11), (9,10), (8,9)]⟩,
  ⟨(114923/3840), [(4,4), (10,11), (13,15), (9,10), (8,9), (7,8), (6,7)]⟩,
  ⟨(293371/9600), [(4,4), (15,18), (9,10), (8,9), (7,8), (6,7)]⟩,
  ⟨(220599/7040), [(3,3), (12,14), (18,23), (8,9), (7,8), (6,7), (5,6)]⟩
]
private theorem ramseyMidpoint23Paths3_checked :
    ramseyCellCheck 33 (383/640) (2483/320) (220599/7040) (⟨0, by decide⟩ : Fin 22) (20413/896)
      ramseyMidpoint23Paths3 = true := by decide +kernel

private def ramseyMidpoint23Paths4 : List (RamseyCell 22) := [
  ⟨(12337/384), [(2,2), (8,9), (11,13), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(316351/9600), [(17,22), (13,16), (7,8), (6,7), (5,6), (4,5), (3,4)]⟩,
  ⟨33, [(18,24), (6,7), (5,6), (4,5), (3,4)]⟩
]
private theorem ramseyMidpoint23Paths4_checked :
    ramseyCellCheck 33 (383/640) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) (220599/7040)
      ramseyMidpoint23Paths4 = true := by decide +kernel

private def ramseyMidpoint23Join0 := ramseyMidpoint23Paths0 ++ ramseyMidpoint23Paths1
private theorem ramseyMidpoint23Join0_checked :
    ramseyCellCheck 33 (383/640) (2483/320) (37007/2176) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint23Join0 = true := ramseyCellCheck_append ramseyMidpoint23Paths0_checked ramseyMidpoint23Paths1_checked

private def ramseyMidpoint23Join1 := ramseyMidpoint23Paths2 ++ ramseyMidpoint23Paths3
private theorem ramseyMidpoint23Join1_checked :
    ramseyCellCheck 33 (383/640) (2483/320) (220599/7040) (⟨0, by decide⟩ : Fin 22) (37007/2176)
      ramseyMidpoint23Join1 = true := ramseyCellCheck_append ramseyMidpoint23Paths2_checked ramseyMidpoint23Paths3_checked

private def ramseyMidpoint23Join2 := ramseyMidpoint23Join0 ++ ramseyMidpoint23Join1
private theorem ramseyMidpoint23Join2_checked :
    ramseyCellCheck 33 (383/640) (2483/320) (220599/7040) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint23Join2 = true := ramseyCellCheck_append ramseyMidpoint23Join0_checked ramseyMidpoint23Join1_checked

private def ramseyMidpoint23Join3 := ramseyMidpoint23Join2 ++ ramseyMidpoint23Paths4
private theorem ramseyMidpoint23Join3_checked :
    ramseyCellCheck 33 (383/640) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint23Join3 = true := ramseyCellCheck_append ramseyMidpoint23Join2_checked ramseyMidpoint23Paths4_checked

private theorem ramseyMidpoint23 : ramseyMaxGap 33 22 (383/640) ≤ (2483/320) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint23Join3_checked
  have h := ramseyBound_of_numericCover 33 (383/640) (2483/320) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab23 :
    ∀ u ∈ Set.Icc ((477/800) : ℝ) (961/1600), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (477/800) (961/1600)
  convert ramseyMidpoint23 using 1 <;> norm_num

private def ramseyMidpoint24Paths0 : List (RamseyCell 22) := [
  ⟨(26213/41600), [(7,1), (16,5), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(33583/25600), [(6,1), (9,2), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(12647/6400), [(9,2), (11,3), (5,1), (4,1), (10,3), (2,1)]⟩,
  ⟨(26857/9600), [(11,3), (16,6), (8,2), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(86383/25600), [(5,1), (10,3), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(38797/9600), [(12,4), (15,6), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(117247/25600), [(4,1), (9,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(50371/9600), [(7,2), (11,4), (14,6), (6,2), (2,1), (1,1)]⟩,
  ⟨(114379/19200), [(18,9), (19,10), (12,5), (8,3), (2,1), (5,2), (1,1)]⟩,
  ⟨(63973/9600), [(12,5), (16,8), (17,9), (18,10), (11,5), (1,1)]⟩,
  ⟨(187903/25600), [(8,3), (18,10), (14,7), (9,4), (15,8), (16,9)]⟩,
  ⟨(75547/9600), [(3,1), (11,5), (15,8), (16,9), (1,1), (10,5)]⟩
]
private theorem ramseyMidpoint24Paths0_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) (75547/9600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint24Paths0 = true := by decide +kernel

private def ramseyMidpoint24Paths1 : List (RamseyCell 22) := [
  ⟨(192973/22400), [(11,5), (15,8), (16,9), (17,10), (18,11), (10,5), (6,3)]⟩,
  ⟨(240703/25600), [(3,1), (17,10), (19,12), (13,7), (10,5), (14,8), (11,6), (16,10)]⟩,
  ⟨(96667/9600), [(13,7), (14,8), (15,9), (16,10), (18,12), (9,5)]⟩,
  ⟨(20837/1920), [(10,5), (15,9), (11,6), (4,2), (12,7), (9,5), (13,8), (3,2)]⟩,
  ⟨(333517/28800), [(8,4), (12,7), (13,8), (14,9), (1,1), (3,2)]⟩,
  ⟨(119449/9600), [(12,7), (13,8), (21,16), (15,10), (7,4), (5,3), (8,5)]⟩,
  ⟨(554213/41600), [(4,2), (10,6), (7,4), (11,7), (12,8), (13,9), (14,10)]⟩,
  ⟨(402317/28800), [(2,1), (11,7), (12,8), (8,5), (14,10), (9,6), (6,4)]⟩,
  ⟨(157801/10880), [(2,1), (12,8), (8,5), (3,2), (9,6), (10,7)]⟩,
  ⟨(437039/28800), [(13,9), (8,5), (5,3), (9,6), (10,7), (11,8), (4,3)]⟩,
  ⟨(854591/54400), [(8,5), (9,6), (10,7), (11,8), (7,5)]⟩,
  ⟨(471761/28800), [(5,3), (9,6), (10,7), (6,4), (12,9), (7,5), (4,3), (8,6)]⟩
]
private theorem ramseyMidpoint24Paths1_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) (471761/28800) (⟨0, by decide⟩ : Fin 22) (75547/9600)
      ramseyMidpoint24Paths1 = true := by decide +kernel

private def ramseyMidpoint24Paths2 : List (RamseyCell 22) := [
  ⟨(920177/54400), [(10,7), (6,4), (1,1), (7,5), (8,6), (2,2)]⟩,
  ⟨(506483/28800), [(11,8), (6,4), (3,2), (7,5), (8,6), (9,7), (2,2)]⟩,
  ⟨(985763/54400), [(6,4), (7,5), (8,6), (9,7), (5,4)]⟩,
  ⟨(108241/5760), [(3,2), (7,5), (8,6), (4,3), (10,8), (5,4), (2,2)]⟩,
  ⟨(428879/22400), [(7,5), (15,13), (11,9), (5,4), (2,2)]⟩,
  ⟨(1188257/60800), [(8,6), (12,10), (18,17), (5,4), (6,5)]⟩,
  ⟨(190693/9600), [(3,2), (10,8), (1,1), (5,4), (2,2), (7,6)]⟩,
  ⟨(221161/10880), [(10,8), (4,3), (5,4), (2,2), (7,6)]⟩,
  ⟨(91177/4480), [(10,8), (4,3), (5,4), (6,5), (7,6)]⟩,
  ⟨(1261559/60800), [(10,8), (17,16), (16,15), (15,14), (2,2), (8,7)]⟩,
  ⟨(202267/9600), [(4,3), (1,1), (6,5), (2,2), (9,8)]⟩,
  ⟨(1171391/54400), [(16,15), (15,14), (14,13), (13,12), (9,8), (3,3)]⟩
]
private theorem ramseyMidpoint24Paths2_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) (1171391/54400) (⟨0, by decide⟩ : Fin 22) (471761/28800)
      ramseyMidpoint24Paths2 = true := by decide +kernel

private def ramseyMidpoint24Paths3 : List (RamseyCell 22) := [
  ⟨(482891/22400), [(19,19), (21,22), (6,5), (9,8), (3,3)]⟩,
  ⟨(1334861/60800), [(4,3), (5,4), (6,5), (10,9), (16,16), (3,3)]⟩,
  ⟨(650317/28800), [(5,4), (1,1), (9,8), (19,20), (15,15), (3,3)]⟩,
  ⟨(1262549/54400), [(12,11), (16,16), (21,23), (15,15), (14,14), (13,13)]⟩,
  ⟨(152959/6400), [(9,8), (18,19), (14,14), (2,2), (3,3), (4,4)]⟩,
  ⟨(3143/128), [(20,22), (14,14), (17,18), (13,13), (12,12), (11,11), (5,5)]⟩,
  ⟨(6427/256), [(17,18), (13,13), (12,12), (11,11), (10,10), (6,6)]⟩,
  ⟨(82433/3200), [(1,1), (11,11), (10,10), (8,8), (19,22), (13,14)]⟩,
  ⟨(507127/19200), [(11,11), (10,10), (9,9), (7,7), (16,18), (18,21), (12,13)]⟩,
  ⟨(1651661/60800), [(1,1), (2,2), (6,6), (12,13), (15,17), (11,12), (19,23)]⟩,
  ⟨(536779/19200), [(1,1), (7,7), (15,17), (17,20), (11,12), (10,11), (16,19)]⟩,
  ⟨(1015193/35200), [(12,13), (6,6), (11,12), (14,16), (20,25), (10,11), (9,10), (8,9)]⟩
]
private theorem ramseyMidpoint24Paths3_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) (1015193/35200) (⟨0, by decide⟩ : Fin 22) (1171391/54400)
      ramseyMidpoint24Paths3 = true := by decide +kernel

private def ramseyMidpoint24Paths4 : List (RamseyCell 22) := [
  ⟨(666961/22400), [(4,4), (10,11), (13,15), (9,10), (8,9), (7,8)]⟩,
  ⟨(292237/9600), [(10,11), (15,18), (9,10), (8,9), (7,8), (6,7)]⟩,
  ⟨(1099079/35200), [(3,3), (12,14), (18,23), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨(307501/9600), [(2,2), (8,9), (11,13), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(834511/25600), [(8,9), (13,16), (7,8), (6,7), (5,6), (4,5), (3,4)]⟩,
  ⟨33, [(21,29), (10,12), (6,7), (5,6), (4,5), (3,4)]⟩
]
private theorem ramseyMidpoint24Paths4_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) (1015193/35200)
      ramseyMidpoint24Paths4 = true := by decide +kernel

private def ramseyMidpoint24Join0 := ramseyMidpoint24Paths0 ++ ramseyMidpoint24Paths1
private theorem ramseyMidpoint24Join0_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) (471761/28800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint24Join0 = true := ramseyCellCheck_append ramseyMidpoint24Paths0_checked ramseyMidpoint24Paths1_checked

private def ramseyMidpoint24Join1 := ramseyMidpoint24Paths2 ++ ramseyMidpoint24Paths3
private theorem ramseyMidpoint24Join1_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) (1015193/35200) (⟨0, by decide⟩ : Fin 22) (471761/28800)
      ramseyMidpoint24Join1 = true := ramseyCellCheck_append ramseyMidpoint24Paths2_checked ramseyMidpoint24Paths3_checked

private def ramseyMidpoint24Join2 := ramseyMidpoint24Join0 ++ ramseyMidpoint24Join1
private theorem ramseyMidpoint24Join2_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) (1015193/35200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint24Join2 = true := ramseyCellCheck_append ramseyMidpoint24Join0_checked ramseyMidpoint24Join1_checked

private def ramseyMidpoint24Join3 := ramseyMidpoint24Join2 ++ ramseyMidpoint24Paths4
private theorem ramseyMidpoint24Join3_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint24Join3 = true := ramseyCellCheck_append ramseyMidpoint24Join2_checked ramseyMidpoint24Paths4_checked

private theorem ramseyMidpoint24 : ramseyMaxGap 33 22 (1929/3200) ≤ (2483/320) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint24Join3_checked
  have h := ramseyBound_of_numericCover 33 (1929/3200) (2483/320) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab24 :
    ∀ u ∈ Set.Icc ((961/1600) : ℝ) (121/200), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (961/1600) (121/200)
  convert ramseyMidpoint24 using 1 <;> norm_num

private def ramseyMidpoint25Paths0 : List (RamseyCell 22) := [
  ⟨(1683/2560), [(10,2), (12,3), (6,1), (5,1), (11,3), (3,1)]⟩,
  ⟨(1001/640), [(6,1), (9,2), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(3397/1600), [(6,1), (11,3), (5,1), (8,2), (4,1), (3,1), (2,1)]⟩,
  ⟨(11691/4160), [(5,1), (8,2), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(7337/2240), [(5,1), (10,3), (4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(6157/1600), [(12,4), (15,6), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(11283/2560), [(15,6), (20,10), (4,1), (9,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(1551/320), [(4,1), (17,8), (18,9), (12,5), (5,2)]⟩,
  ⟨(8867/1600), [(11,4), (14,6), (19,10), (6,2), (8,3), (2,1), (1,1)]⟩,
  ⟨(15363/2560), [(4,1), (20,11), (15,7), (10,4), (2,1), (5,2), (1,1)]⟩,
  ⟨(10817/1600), [(12,5), (16,8), (17,9), (18,10), (5,2), (7,3), (1,1)]⟩,
  ⟨(12007/1600), [(6,2), (18,10), (20,12), (11,5), (9,4), (12,6), (4,2)]⟩
]
private theorem ramseyMidpoint25Paths0_checked :
    ramseyCellCheck 33 (39/64) (1203/160) (12007/1600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint25Paths0 = true := by decide +kernel

private def ramseyMidpoint25Paths1 : List (RamseyCell 22) := [
  ⟨(13197/1600), [(14,7), (11,5), (15,8), (16,9), (17,10), (13,7), (6,3)]⟩,
  ⟨(14337/1600), [(3,1), (5,2), (2,1), (10,5), (8,4), (11,6)]⟩,
  ⟨(3151/320), [(7,3), (13,7), (10,5), (14,8), (15,9), (16,10), (18,12), (9,5)]⟩,
  ⟨(17097/1600), [(10,5), (15,9), (11,6), (6,3), (12,7), (9,5), (13,8), (3,2)]⟩,
  ⟨(7261/640), [(8,4), (6,3), (9,5), (1,1), (3,2)]⟩,
  ⟨(3931/320), [(12,7), (13,8), (14,9), (16,11), (7,4), (5,3), (11,7), (8,5)]⟩,
  ⟨(20997/1600), [(4,2), (10,6), (7,4), (11,7), (12,8), (13,9), (14,10)]⟩,
  ⟨(13177/960), [(10,6), (11,7), (12,8), (13,9), (16,12), (6,4)]⟩,
  ⟨(77931/5440), [(11,7), (12,8), (8,5), (1,1), (9,6), (6,4), (10,7)]⟩,
  ⟨(14347/960), [(12,8), (15,11), (5,3), (3,2), (9,6), (10,7), (11,8)]⟩,
  ⟨(84561/5440), [(8,5), (5,3), (9,6), (10,7), (11,8), (7,5)]⟩,
  ⟨(15517/960), [(5,3), (9,6), (10,7), (11,8), (14,11), (4,3), (2,2)]⟩
]
private theorem ramseyMidpoint25Paths1_checked :
    ramseyCellCheck 33 (39/64) (1203/160) (15517/960) (⟨0, by decide⟩ : Fin 22) (12007/1600)
      ramseyMidpoint25Paths1 = true := by decide +kernel

private def ramseyMidpoint25Paths2 : List (RamseyCell 22) := [
  ⟨(91191/5440), [(9,6), (10,7), (6,4), (1,1), (7,5), (4,3), (8,6), (2,2)]⟩,
  ⟨(27657/1600), [(11,8), (12,9), (3,2), (1,1), (7,5), (8,6), (9,7)]⟩,
  ⟨(97821/5440), [(6,4), (3,2), (7,5), (8,6), (9,7), (5,4)]⟩,
  ⟨(29607/1600), [(6,4), (7,5), (8,6), (9,7), (11,9), (2,2)]⟩,
  ⟨(42363/2240), [(3,2), (8,6), (1,1), (11,9), (5,4), (2,2)]⟩,
  ⟨(42561/2240), [(7,5), (15,13), (11,9), (5,4), (2,2)]⟩,
  ⟨(117831/6080), [(8,6), (12,10), (18,17), (5,4), (6,5)]⟩,
  ⟨(50403/2560), [(3,2), (10,8), (1,1), (5,4), (6,5), (7,6)]⟩,
  ⟨(109611/5440), [(10,8), (4,3), (1,1), (5,4), (2,2), (7,6)]⟩,
  ⟨(45291/2240), [(10,8), (4,3), (5,4), (6,5), (7,6)]⟩,
  ⟨(125241/6080), [(10,8), (17,16), (4,3), (16,15), (15,14), (2,2), (8,7)]⟩,
  ⟨(53523/2560), [(4,3), (5,4), (6,5), (2,2), (9,8)]⟩
]
private theorem ramseyMidpoint25Paths2_checked :
    ramseyCellCheck 33 (39/64) (1203/160) (53523/2560) (⟨0, by decide⟩ : Fin 22) (15517/960)
      ramseyMidpoint25Paths2 = true := by decide +kernel

private def ramseyMidpoint25Paths3 : List (RamseyCell 22) := [
  ⟨(116241/5440), [(16,15), (15,14), (14,13), (13,12), (9,8), (3,3)]⟩,
  ⟨(48021/2240), [(19,19), (21,22), (6,5), (9,8), (3,3)]⟩,
  ⟨(132651/6080), [(4,3), (5,4), (6,5), (10,9), (16,16), (3,3)]⟩,
  ⟨(14343/640), [(14,13), (13,12), (12,11), (9,8), (19,20), (15,15), (3,3)]⟩,
  ⟨(138951/6080), [(12,11), (16,16), (21,23), (2,2), (18,19), (3,3), (4,4)]⟩,
  ⟨(59763/2560), [(5,4), (7,6), (15,15), (18,19), (2,2), (3,3), (4,4)]⟩,
  ⟨(146361/6080), [(6,5), (18,19), (20,22), (14,14), (17,18), (2,2), (3,3), (4,4)]⟩,
  ⟨(62883/2560), [(14,14), (17,18), (13,13), (16,17), (11,11), (9,9)]⟩,
  ⟨(56617/2240), [(13,13), (12,12), (11,11), (3,3), (9,9), (17,19), (19,22)]⟩,
  ⟨(66003/2560), [(1,1), (2,2), (3,3), (5,5), (13,14), (16,18)]⟩,
  ⟨(42303/1600), [(1,1), (2,2), (8,8), (16,18), (18,21), (12,13), (15,17)]⟩,
  ⟨(26047/960), [(1,1), (2,2), (4,4), (12,13), (15,17), (11,12), (14,16)]⟩
]
private theorem ramseyMidpoint25Paths3_checked :
    ramseyCellCheck 33 (39/64) (1203/160) (26047/960) (⟨0, by decide⟩ : Fin 22) (53523/2560)
      ramseyMidpoint25Paths3 = true := by decide +kernel

private def ramseyMidpoint25Paths4 : List (RamseyCell 22) := [
  ⟨(71283/2560), [(1,1), (2,2), (12,13), (17,20), (11,12), (14,16), (10,11), (16,19)]⟩,
  ⟨(118971/4160), [(12,13), (6,6), (11,12), (14,16), (20,25), (10,11), (9,10), (8,9)]⟩,
  ⟨(9411/320), [(5,5), (16,19), (10,11), (13,15), (9,10), (8,9), (7,8)]⟩,
  ⟨(48397/1600), [(5,5), (13,15), (15,18), (9,10), (12,14), (8,9), (7,8), (6,7)]⟩,
  ⟨(69123/2240), [(4,4), (9,10), (12,14), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨(50347/1600), [(9,10), (14,17), (8,9), (11,13), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(196011/6080), [(8,9), (11,13), (17,22), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(73863/2240), [(13,16), (7,8), (10,12), (6,7), (5,6), (4,5), (3,4)]⟩,
  ⟨33, [(10,12), (6,7), (9,11), (4,5), (3,4)]⟩
]
private theorem ramseyMidpoint25Paths4_checked :
    ramseyCellCheck 33 (39/64) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (26047/960)
      ramseyMidpoint25Paths4 = true := by decide +kernel

private def ramseyMidpoint25Join0 := ramseyMidpoint25Paths0 ++ ramseyMidpoint25Paths1
private theorem ramseyMidpoint25Join0_checked :
    ramseyCellCheck 33 (39/64) (1203/160) (15517/960) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint25Join0 = true := ramseyCellCheck_append ramseyMidpoint25Paths0_checked ramseyMidpoint25Paths1_checked

private def ramseyMidpoint25Join1 := ramseyMidpoint25Paths2 ++ ramseyMidpoint25Paths3
private theorem ramseyMidpoint25Join1_checked :
    ramseyCellCheck 33 (39/64) (1203/160) (26047/960) (⟨0, by decide⟩ : Fin 22) (15517/960)
      ramseyMidpoint25Join1 = true := ramseyCellCheck_append ramseyMidpoint25Paths2_checked ramseyMidpoint25Paths3_checked

private def ramseyMidpoint25Join2 := ramseyMidpoint25Join0 ++ ramseyMidpoint25Join1
private theorem ramseyMidpoint25Join2_checked :
    ramseyCellCheck 33 (39/64) (1203/160) (26047/960) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint25Join2 = true := ramseyCellCheck_append ramseyMidpoint25Join0_checked ramseyMidpoint25Join1_checked

private def ramseyMidpoint25Join3 := ramseyMidpoint25Join2 ++ ramseyMidpoint25Paths4
private theorem ramseyMidpoint25Join3_checked :
    ramseyCellCheck 33 (39/64) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint25Join3 = true := ramseyCellCheck_append ramseyMidpoint25Join2_checked ramseyMidpoint25Paths4_checked

private theorem ramseyMidpoint25 : ramseyMaxGap 33 22 (39/64) ≤ (1203/160) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint25Join3_checked
  have h := ramseyBound_of_numericCover 33 (39/64) (1203/160) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab25 :
    ∀ u ∈ Set.Icc ((121/200) : ℝ) (491/800), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (121/200) (491/800)
  convert ramseyMidpoint25 using 1 <;> norm_num

private def ramseyMidpoint26Paths0 : List (RamseyCell 22) := [
  ⟨(1153/1600), [(7,1), (12,3), (6,1), (9,2), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(2259/1600), [(6,1), (9,2), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(27327/12800), [(6,1), (13,4), (5,1), (8,2), (4,1), (3,1), (2,1)]⟩,
  ⟨(4237/1600), [(5,1), (8,2), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(10487/3200), [(17,7), (12,4), (4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(1243/320), [(12,4), (15,6), (4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(23941/5440), [(20,10), (21,11), (4,1), (9,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(64303/12800), [(7,2), (11,4), (14,6), (6,2), (2,1), (1,1)]⟩,
  ⟨(100371/17600), [(18,9), (19,10), (21,12), (3,1), (8,3), (2,1), (5,2), (1,1)]⟩,
  ⟨(34501/5440), [(15,7), (12,5), (10,4), (13,6), (2,1), (5,2), (1,1)]⟩,
  ⟨(90623/12800), [(10,4), (17,9), (18,10), (19,11), (14,7), (9,4), (1,1), (4,2)]⟩,
  ⟨(101199/12800), [(3,1), (11,5), (15,8), (16,9), (17,10), (10,5), (6,3)]⟩
]
private theorem ramseyMidpoint26Paths0_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) (101199/12800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint26Paths0 = true := by decide +kernel

private def ramseyMidpoint26Paths1 : List (RamseyCell 22) := [
  ⟨(93893/11200), [(3,1), (9,4), (17,10), (19,12), (10,5), (6,3)]⟩,
  ⟨(585/64), [(3,1), (5,2), (2,1), (10,5), (14,8), (15,9), (16,10)]⟩,
  ⟨(15669/1600), [(7,3), (13,7), (14,8), (15,9), (16,10), (18,12), (9,5)]⟩,
  ⟨(117709/11200), [(10,5), (15,9), (11,6), (6,3), (12,7), (9,5), (13,8), (3,2)]⟩,
  ⟨(35913/3200), [(17,11), (11,6), (8,4), (6,3), (9,5), (1,1), (3,2)]⟩,
  ⟨(19403/1600), [(12,7), (13,8), (14,9), (16,11), (7,4), (5,3), (11,7), (8,5)]⟩,
  ⟨(20731/1600), [(6,3), (4,2), (10,6), (7,4), (11,7), (12,8), (13,9), (14,10)]⟩,
  ⟨(64499/4800), [(10,6), (11,7), (12,8), (8,5), (14,10), (9,6)]⟩,
  ⟨(76741/5440), [(4,2), (11,7), (12,8), (5,3), (3,2), (9,6), (6,4), (10,7)]⟩,
  ⟨(70433/4800), [(12,8), (14,10), (5,3), (3,2), (9,6), (10,7), (11,8)]⟩,
  ⟨(196303/12800), [(2,1), (8,5), (5,3), (9,6), (10,7), (11,8), (4,3)]⟩,
  ⟨(76367/4800), [(5,3), (9,6), (10,7), (11,8), (13,10), (4,3), (2,2)]⟩
]
private theorem ramseyMidpoint26Paths1_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) (76367/4800) (⟨0, by decide⟩ : Fin 22) (101199/12800)
      ramseyMidpoint26Paths1 = true := by decide +kernel

private def ramseyMidpoint26Paths2 : List (RamseyCell 22) := [
  ⟨(212127/12800), [(9,6), (10,7), (3,2), (1,1), (7,5), (4,3), (8,6)]⟩,
  ⟨(5467/320), [(10,7), (12,9), (3,2), (1,1), (7,5), (8,6), (9,7)]⟩,
  ⟨(227951/12800), [(6,4), (3,2), (7,5), (8,6), (9,7), (2,2)]⟩,
  ⟨(29313/1600), [(18,16), (17,15), (16,14), (20,19), (11,9), (2,2)]⟩,
  ⟨(211139/11200), [(7,5), (8,6), (9,7), (11,9), (5,4), (2,2)]⟩,
  ⟨(583037/30400), [(7,5), (8,6), (12,10), (18,17), (5,4), (6,5)]⟩,
  ⟨(249103/12800), [(3,2), (9,7), (1,1), (5,4), (6,5)]⟩,
  ⟨(108421/5440), [(8,6), (10,8), (4,3), (1,1), (5,4), (2,2), (7,6)]⟩,
  ⟨(44997/2240), [(10,8), (4,3), (5,4), (6,5), (7,6)]⟩,
  ⟨(620619/30400), [(11,9), (17,16), (4,3), (16,15), (15,14), (2,2), (13,12)]⟩,
  ⟨(264927/12800), [(4,3), (5,4), (6,5), (2,2), (8,7)]⟩,
  ⟨(575731/27200), [(16,15), (15,14), (14,13), (13,12), (9,8), (3,3)]⟩
]
private theorem ramseyMidpoint26Paths2_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) (575731/27200) (⟨0, by decide⟩ : Fin 22) (76367/4800)
      ramseyMidpoint26Paths2 = true := by decide +kernel

private def ramseyMidpoint26Paths3 : List (RamseyCell 22) := [
  ⟨(238831/11200), [(4,3), (5,4), (6,5), (7,6), (9,8), (3,3)]⟩,
  ⟨(118981/5440), [(4,3), (5,4), (6,5), (10,9), (16,16), (19,20), (3,3)]⟩,
  ⟨(609357/27200), [(5,4), (11,10), (16,16), (21,23), (15,15), (3,3)]⟩,
  ⟨(36801/1600), [(12,11), (11,10), (21,23), (15,15), (18,19), (14,14), (13,13)]⟩,
  ⟨(301823/12800), [(9,8), (18,19), (20,22), (14,14), (2,2), (3,3), (4,4)]⟩,
  ⟨(38779/1600), [(20,22), (14,14), (17,18), (13,13), (12,12), (11,11), (10,10)]⟩,
  ⟨(278693/11200), [(17,18), (19,21), (13,13), (12,12), (11,11), (10,10), (6,6)]⟩,
  ⟨(40757/1600), [(1,1), (11,11), (10,10), (9,9), (19,22), (13,14)]⟩,
  ⟨(83869/3200), [(1,1), (10,10), (9,9), (7,7), (16,18), (18,21), (12,13)]⟩,
  ⟨(129773/4800), [(1,1), (2,2), (6,6), (12,13), (15,17), (17,20), (14,16)]⟩,
  ⟨(354623/12800), [(9,9), (8,8), (12,13), (17,20), (11,12), (14,16), (10,11), (16,19)]⟩,
  ⟨(589577/20800), [(7,7), (6,6), (11,12), (20,25), (10,11), (9,10), (8,9)]⟩
]
private theorem ramseyMidpoint26Paths3_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) (589577/20800) (⟨0, by decide⟩ : Fin 22) (575731/27200)
      ramseyMidpoint26Paths3 = true := by decide +kernel

private def ramseyMidpoint26Paths4 : List (RamseyCell 22) := [
  ⟨(46691/1600), [(6,6), (14,16), (16,19), (10,11), (13,15), (9,10), (8,9), (7,8)]⟩,
  ⟨(48019/1600), [(4,4), (13,15), (15,18), (9,10), (12,14), (8,9), (7,8), (6,7)]⟩,
  ⟨(98401/3200), [(1,1), (9,10), (12,14), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨(49997/1600), [(2,2), (14,17), (8,9), (11,13), (7,8), (6,7), (5,6)]⟩,
  ⟨(666719/20800), [(8,9), (11,13), (17,22), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(366571/11200), [(13,16), (7,8), (10,12), (6,7), (5,6), (4,5), (3,4)]⟩,
  ⟨33, [(10,12), (6,7), (9,11), (4,5), (3,4)]⟩
]
private theorem ramseyMidpoint26Paths4_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (589577/20800)
      ramseyMidpoint26Paths4 = true := by decide +kernel

private def ramseyMidpoint26Join0 := ramseyMidpoint26Paths0 ++ ramseyMidpoint26Paths1
private theorem ramseyMidpoint26Join0_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) (76367/4800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint26Join0 = true := ramseyCellCheck_append ramseyMidpoint26Paths0_checked ramseyMidpoint26Paths1_checked

private def ramseyMidpoint26Join1 := ramseyMidpoint26Paths2 ++ ramseyMidpoint26Paths3
private theorem ramseyMidpoint26Join1_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) (589577/20800) (⟨0, by decide⟩ : Fin 22) (76367/4800)
      ramseyMidpoint26Join1 = true := ramseyCellCheck_append ramseyMidpoint26Paths2_checked ramseyMidpoint26Paths3_checked

private def ramseyMidpoint26Join2 := ramseyMidpoint26Join0 ++ ramseyMidpoint26Join1
private theorem ramseyMidpoint26Join2_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) (589577/20800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint26Join2 = true := ramseyCellCheck_append ramseyMidpoint26Join0_checked ramseyMidpoint26Join1_checked

private def ramseyMidpoint26Join3 := ramseyMidpoint26Join2 ++ ramseyMidpoint26Paths4
private theorem ramseyMidpoint26Join3_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint26Join3 = true := ramseyCellCheck_append ramseyMidpoint26Join2_checked ramseyMidpoint26Paths4_checked

private theorem ramseyMidpoint26 : ramseyMaxGap 33 22 (989/1600) ≤ (1203/160) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint26Join3_checked
  have h := ramseyBound_of_numericCover 33 (989/1600) (1203/160) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab26 :
    ∀ u ∈ Set.Icc ((491/800) : ℝ) (249/400), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (491/800) (249/400)
  convert ramseyMidpoint26 using 1 <;> norm_num
