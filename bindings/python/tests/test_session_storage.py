"""The public Session storage controls cross the generated Python/C ABI."""
import tempfile
import unittest

from judgment import JudgmentError, LibErrorKind, Session


class SessionStorage(unittest.TestCase):
    def test_live_memory_limit(self):
        session = Session()
        session.declare_type('T')
        used, old = session.memory_used(), session.memory_limit()
        self.assertGreater(used, 0)
        with self.assertRaises(JudgmentError) as caught:
            session.set_memory_limit(used - 1)
        self.assertEqual(caught.exception.kind, LibErrorKind.LIMIT)
        self.assertEqual(session.memory_limit(), old)
        work = session.work_remaining()
        session.set_memory_limit(used)
        self.assertEqual(session.memory_limit(), used)
        self.assertEqual(session.work_remaining(), work)
        session.set_memory_limit(2**64 - 1)
        self.assertEqual(session.memory_limit(), 2**64 - 1)
        with self.assertRaises((ValueError, OverflowError)):
            session.set_memory_limit(-1)

    def test_spill_configuration_and_closed_session(self):
        session = Session()
        self.assertEqual(session.spill(), 0)
        with tempfile.TemporaryDirectory() as directory:
            session.set_spill_directory(directory)
            session.set_spill_directory('')
            session.set_spill_directory(directory)
            with self.assertRaises(JudgmentError) as caught:
                session.set_spill_directory(directory + '\0invalid')
            self.assertEqual(caught.exception.kind, LibErrorKind.SHAPE)
            snapshot = session.seal()
            reopened = Session.open(snapshot)
            reopened.set_spill_directory(directory)
            reopened.spill()
            with self.assertRaises(JudgmentError) as caught:
                session.set_memory_limit(2**64 - 1)
            self.assertEqual(caught.exception.kind, LibErrorKind.SHAPE)
            del reopened, snapshot, session


if __name__ == '__main__':
    unittest.main()
