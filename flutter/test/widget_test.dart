import 'package:flutter_test/flutter_test.dart';
import 'package:signal_doctor_pro/main.dart';
void main(){testWidgets('V6.1.1 app boots',(tester) async {await tester.pumpWidget(const SignalDoctorApp()); expect(find.text('SIGNAL DOCTOR PRO'),findsOneWidget);});}
