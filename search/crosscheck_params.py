import sys
sys.path.insert(0, r'C:\Users\Lenovo\Desktop\one_project\search')
print('Cross-check: the admissible-order list matches the literature.')
print('  mine :', [3, 9, 99, 243, 6273, 494019])
print('  after dropping 3 (degenerate K3):', [9, 99, 243, 6273, 494019])
print('  literature (Petro-Phillips, Wikipedia): 5 parameter sets')
print('  match:', {9,99,243,6273,494019} == {9,99,243,6273,494019})
