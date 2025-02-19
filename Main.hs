{-# LANGUAGE CPP #-}
{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE TupleSections #-}
{-# LANGUAGE OverloadedStrings #-}
module Main where

import GHC.Generics

import Control.Monad
import Control.Arrow hiding (loop, left, right)
import Control.Exception
import Control.Concurrent
import Control.Applicative
import Control.Monad.Combinators.Expr

import System.IO
import System.IO.Unsafe

import System.Process
import System.Environment

import Data.List
import Data.List.NonEmpty (NonEmpty (..), (<|))

import Data.Functor
import Data.Functor.Identity (Identity (..))

import Data.Set (Set)
import Data.Ord
import Data.Char
import Data.Void (Void)
import Data.Time
import Data.Heap (Heap, Entry (..))
import Data.Tuple
import Data.Maybe
import Data.Array
import Data.Graph hiding (Tree (..), dfs)
import Data.Vector (Vector)
import Data.Monoid
import Data.Function
import Data.MemoTrie
import Data.Sequence (Seq (..), (|>))
import Data.Map.Strict (Map)
import Data.Tree.Pretty
import Data.Containers.ListUtils

import Data.Aeson
import Data.Aeson.Types

import Algebra.Graph.AdjacencyMap hiding (tree)
import Algebra.Graph.AdjacencyMap.Algorithm hiding (bfs, dfs)

import Numeric.Natural

import Text.Read (readMaybe)
import Text.Megaparsec
import Text.Megaparsec.Char

import Test.Hspec
import Test.Hspec.Core.Runner

import Test.LeanCheck.Instances ()

import Test.QuickCheck hiding (Result (..))
import Test.QuickCheck.Instances ()

import qualified Data.Set as S
import qualified Data.Text as T
import qualified Data.Heap as H
import qualified Data.Tree as TR
import qualified Data.Graph as G
import qualified Data.Vector as V
import qualified Data.Sequence as SS
import qualified Data.Foldable1 as F1
import qualified Data.Map.Strict as M
import qualified Data.List.NonEmpty as NE
import qualified Test.Hspec.LeanCheck as LC
import qualified Text.Megaparsec.Char.Lexer as L

import Debug.Trace (trace)

type Handles = (Handle,Handle,Handle)
type RoseTree = TR.Tree

trace' :: Show a => String -> a -> a
trace' s x = trace (s ++ ": " ++ show x) x

read' :: Read a => String -> a
read' x = fromMaybe (error $ "read failed: " ++ x) (readMaybe x)

sed :: String -> String -> String
sed pat = unsafePerformIO . readProcess "sed" ["-E", pat]

setup :: IO Handles
setup = do
  (hi,ho,he,_) <- runInteractiveCommand "python3 a.py"
  hSetBuffering hi NoBuffering
  _ <- forkIO $ do
    errContents <- hGetContents he
    hPutStrLn stderr ("\n" ++ errContents)
  pure (hi,ho,he)

-- Trees ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

-- | Binary tree.
data Tree a = Nil | Node a (Tree a) (Tree a)
  deriving (Eq, Ord, Read, Show)

-- | Singleton tree.
leaf :: a -> Tree a
leaf x = Node x Nil Nil

-- | A 'fill-in-at-the-end' version of `zipWith`.
zipWith' :: (a -> a -> a) -> [a] -> [a] -> [a]
zipWith' _ xs [] = xs
zipWith' _ [] xs = xs
zipWith' f (x:xs) (y:ys) = f x y : zipWith' f xs ys

inorder :: Tree a -> [a]
inorder Nil = []
inorder (Node x l r) = inorder l ++ [x] ++ inorder r

postorder :: Tree a -> [a]
postorder Nil = []
postorder (Node x l r) = postorder l ++ postorder r ++ [x]

preorder :: Tree a -> [a]
preorder Nil = []
preorder (Node x l r) = x : (preorder l ++ preorder r)

levelorder :: Tree a -> [[a]]
levelorder Nil = []
levelorder (Node a l r) = [a] : zipWith' (++) (levelorder l) (levelorder r)

-- | Python-parseable serialization of a binary tree.
serialize :: Show a => Tree a -> String
serialize Nil          = "None"
serialize (Node x l r) = concat ["TreeNode(", show x, ",", serialize l, ",", serialize r, ")"]

-- | Arbitrary binary trees.
instance Arbitrary a => Arbitrary (Tree a) where
   arbitrary = frequency [
       (3, pure Nil)
     , (1, Node <$> arbitrary <*> arbitrary <*> arbitrary)
     ]

-- | Infinite streams.
data SS a = a :< SS a
infixr 5 :<

-- | Binary tree (possibly non-complete) from breadth-first traversal.
bft :: [Maybe a] -> Tree a
bft xs = tree
  where
    tree :< subtrees = go xs subtrees

    go :: [Maybe a] -> SS (Tree a) -> SS (Tree a)
    go (Nothing : as) ys = Nil          :< go as ys
    go (Just a  : as) ys = Node a b1 b2 :< go as bs
      where
        {-# NOINLINE b2bs #-}
        b1 :< b2bs = ys
        b2 :< bs = b2bs
    go [] _ = fix (Nil :<)

-- | Parse a leetcode-style list representation of a binary tree.
parseTree :: Read a => String -> Tree a
parseTree = bft . read' . sed "s/null/Nothing/g ; s/([0-9]+)/Just \\1/g"

-- | Rose tree from binary tree.
toRose :: Tree a -> Maybe (RoseTree a)
toRose Nil          = Nothing
toRose (Node x l r) = Just (TR.Node x (catMaybes [toRose l, toRose r]))

-- | Convert values of a rose tree to strings.
stringify :: Show a => RoseTree a -> RoseTree String
stringify (TR.Node x children) = TR.Node (show x) (map stringify children)

-- | Pretty print a binary tree.
display :: Show a => Tree a -> String
display tree = maybe "" (drawVerticalTree . stringify) (toRose tree)

-- Search ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

-- | Shortcut for @'dfsOn' 'id'@
dfs :: Ord a => (a -> [a]) -> a -> [a]
dfs = dfsOn id
{-# INLINE dfs #-}

-- | Shortcut for @'dfsOnN' 'id'@
dfsN :: Ord a => (a -> [a]) -> [a] -> [a]
dfsN = dfsOnN id
{-# INLINE dfsN #-}

-- | Depth-first search.
--
-- Generates the list of unique visited states from a
-- given starting state. States are unique up to the
-- characterizing function.
dfsOn ::
  Ord r =>
  (a -> r)   {- ^ state characterization              -} ->
  (a -> [a]) {- ^ successors function                 -} ->
  a          {- ^ initial state                       -} ->
  [a]        {- ^ visited states in depth-first order -}
dfsOn rep next start = dfsOnN rep next [start]
{-# INLINE dfsOn #-}

-- | Depth-first search.
--
-- Generates the list of unique visited states from a
-- given starting state. States are unique up to the
-- characterizing function.
dfsOnN ::
  Ord r =>
  (a -> r)   {- ^ state characterization              -} ->
  (a -> [a]) {- ^ successors function                 -} ->
  [a]        {- ^ initial states                      -} ->
  [a]        {- ^ visited states in depth-first order -}
dfsOnN rep next = loop S.empty
  where
    loop _ [] = []
    loop !seen (x:xs)
      | S.member r seen =     loop seen xs
      | otherwise       = x : loop seen1 (next x ++ xs)
      where
        r     = rep x
        seen1 = S.insert r seen

-- | Shortcut for @'bfsOn' 'id'@
bfs :: Ord a => (a -> [a]) -> a -> [a]
bfs = bfsOn id
{-# INLINE bfs #-}

-- | Shortcut for @'bfsOnN' 'id'@
bfsN :: Ord a => (a -> [a]) -> [a] -> [a]
bfsN = bfsOnN id
{-# INLINE bfsN #-}

-- | Enumerate the reachable states in breadth-first order
-- given a successor state function and initial state.
--
-- States are compared for equality using the representative
-- function. If the representatives are equal the state is
-- considered already visited.
{-# INLINE [0] bfsOn #-}
bfsOn ::
  Ord r =>
  (a -> r)   {- ^ representative function   -} ->
  (a -> [a]) {- ^ successor state generator -} ->
  a          {- ^ initial state             -} ->
  [a]        {- ^ reachable states          -}
bfsOn rep next start = bfsOnN rep next [start]

-- | Generalization of 'bfsOn' allowing multiple
-- initial states to be considered.
bfsOnN ::
  Ord r =>
  (a -> r)   {- ^ representative function   -} ->
  (a -> [a]) {- ^ successor state generator -} ->
  [a]        {- ^ initial states            -} ->
  [a]        {- ^ reachable states          -}
bfsOnN rep next start = loop S.empty (SS.fromList start)
  where
    loop _ Empty = []
    loop !seen (x :<| q)
        | S.member r seen =     loop seen  q
        | otherwise       = x : loop seen' q'
        where
          r     = rep x
          seen' = S.insert r seen
          q'    = foldl' (|>) q (next x)
{-# INLINE [0] bfsOnN #-}

-- Solution ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

-- | For safety we'd want all of these to be newtypes, possibly.
type MCC = String
type TxId = String
type CardId = String
type Amount = Double
type Merchant = String

data Status = Pending | Posted | Declined deriving (Eq, Ord, Show)
data Currency = USD | EUR deriving (Eq, Ord, Show, Generic)

newtype Obj = Obj { transactions :: [Transaction] } deriving (Eq, Ord, Show, Generic)

data Transaction = Transaction
  { txId :: TxId
  , txMerchant :: Merchant
  , txAmt :: Amount
  , txTime :: UTCTime
  , txCard :: CardId
  , txStatus :: Status
  , txMCC :: MCC
  , txCurrency :: Currency
  }
  deriving (Eq, Ord)

instance Show Transaction where
  show tx = unwords
    [ "Transaction"
    , txId tx
    , show (txTime tx)
    , txCard tx
    , txMCC tx
    , show (txCurrency tx)
    , show (txStatus tx)
    , show (txAmt tx)
    , "\t"
    , txMerchant tx
    ]

parseUTCTime :: Value -> Parser UTCTime
parseUTCTime = withText "UTCTime" $ \t ->
  case parseTimeM True defaultTimeLocale "%Y-%m-%dT%H:%M:%SZ" (T.unpack t) of
    Just ut -> pure ut
    Nothing -> fail $ "Failed parsing UTCTime, invalid value: " ++ T.unpack t

instance FromJSON Obj where
instance FromJSON Currency where

instance FromJSON Status where
  parseJSON = withText "Status" $ \t -> case t of
    "pending"  -> pure Pending
    "posted"   -> pure Posted
    "declined" -> pure Declined
    _ -> fail $ "Invalid status: " ++ T.unpack t

instance FromJSON Transaction where
  parseJSON (Object v) = Transaction
    <$> v .: "id"
    <*> v .: "merchant"
    <*> v .: "amount"
    <*> (v .: "timestamp" >>= parseUTCTime)
    <*> v .: "card_id"
    <*> v .: "status"
    <*> v .: "mcc"
    <*> v .: "currency"
  parseJSON invalid =
    prependFailure "Parse failed for 'Transaction': " (typeMismatch "Object" invalid)

-- | Equivalence class for duplicate transactions.
data Duplicate = Duplicate Merchant Amount CardId UTCTime deriving (Ord, Show)

instance Eq Duplicate where
  Duplicate m1 amt1 card1 time1 == Duplicate m2 amt2 card2 time2 =
    m1 == m2 && amt1 == amt2 && card1 == card2 && abs (diffUTCTime time1 time2) < 300

toDuplicate :: Transaction -> Duplicate
toDuplicate tx = Duplicate (txMerchant tx) (txAmt tx) (txCard tx) (txTime tx)

-- Entrypoint ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

showVol :: NonEmpty Transaction -> String
showVol txs@(tx :| _) = txMerchant tx ++ ": " ++ show (length txs)

showAvgAmt :: (MCC, Amount) -> String
showAvgAmt (mcc, amt) = mcc ++ ": " ++ show amt

topNByVol :: Int -> [Transaction] -> [NonEmpty Transaction]
topNByVol n = take n . sortOn (Down . length) . NE.groupAllWith txMerchant

-- | Only safe when list is nonempty! Otherwise exception: divide by zero!
avgAmt :: NonEmpty Transaction -> (MCC, Amount)
avgAmt txs@(tx :| _) = (txMCC tx, sum (NE.map txAmt txs) / fromIntegral (length txs))

avgAmtByMCC :: [Transaction] -> [(MCC, Amount)]
avgAmtByMCC = map avgAmt . NE.groupAllWith txMCC . filter ((/= Declined) . txStatus)

printDup :: NonEmpty Transaction -> IO ()
printDup ts = mapM_ print ts >> putStrLn ""

run :: Obj -> IO ()
run (Obj txs) = do
  putStrLn "\nTop 5 merchants by tx vol\n~~~~~~~~~~~~~~~~~~~~~~~~~"
  mapM_ (putStrLn . showVol) $ topNByVol 5 txs
  putStrLn "\nDuplicate tx groups\n~~~~~~~~~~~~~~~~~~~"
  mapM_ printDup $ NE.groupAllWith toDuplicate txs
  putStrLn "\nAvg amt by merchant category\n~~~~~~~~~~~~~~~~~~~~~~~~~~~~"
  mapM_ (putStrLn . showAvgAmt) $ avgAmtByMCC txs

parseArgs :: [String] -> IO ()
parseArgs [filepath] = eitherDecodeFileStrict filepath >>= either error run
parseArgs args = error $ "bad args: " ++ show args

#ifdef TESTSUITE
main :: IO ()
main = do
  hspecWith defaultConfig { configFailFast = True, configColorMode = ColorAlways } $ do
    let testTime :: UTCTime
        testTime = UTCTime (fromGregorian 2020 1 1) 0

    describe "showVol" $ do
      it "returns the merchant and volume of transactions" $ do
        let tx = Transaction "tx1" "Alice" 10.0 testTime "card1" Posted "1234" USD
            txs = tx :| [tx, tx]
        showVol txs `shouldBe` "Alice: 3"

    describe "showAvgAmt" $ do
      it "formats the MCC and average amount correctly" $ do
        showAvgAmt ("1234", 15.0) `shouldBe` "1234: 15.0"

    describe "topNByVol" $ do
      it "groups transactions by merchant and returns top N groups by volume" $ do
        let tx1 = Transaction "tx1" "Alice" 10.0 testTime "card1" Posted "1234" USD
            tx2 = Transaction "tx2" "Alice" 20.0 testTime "card1" Posted "1234" USD
            tx3 = Transaction "tx3" "Bob"   30.0 testTime "card2" Pending "5678" EUR
            tx4 = Transaction "tx4" "Bob"   40.0 testTime "card2" Posted "5678" EUR
            groups = topNByVol 2 [tx1, tx2, tx3, tx4]
        length groups `shouldBe` 2
        -- Each group should contain 2 transactions
        all (\grp -> length grp == 2) groups `shouldBe` True

    describe "avgAmt" $ do
      it "calculates the average amount for a group of transactions" $ do
        let tx1 = Transaction "tx1" "Alice" 10.0 testTime "card1" Posted "1234" USD
            tx2 = Transaction "tx2" "Alice" 20.0 testTime "card1" Posted "1234" USD
            ne = tx1 :| [tx2]
        avgAmt ne `shouldBe` ("1234", 15.0)

    describe "avgAmtByMCC" $ do
      it "groups transactions by MCC (ignoring Declined) and computes averages" $ do
        let tx1 = Transaction "tx1" "Alice" 10.0 testTime "card1" Posted "1234" USD
            tx2 = Transaction "tx2" "Alice" 20.0 testTime "card1" Posted "1234" USD
            tx3 = Transaction "tx3" "Bob"   30.0 testTime "card2" Pending "5678" EUR
            tx4 = Transaction "tx4" "Alice" 40.0 testTime "card1" Declined "1234" USD
            tx5 = Transaction "tx5" "Bob"   50.0 testTime "card2" Posted "5678" EUR
            result = avgAmtByMCC [tx1, tx2, tx3, tx4, tx5]
        -- The Declined transaction (tx4) should be filtered out.
        result `shouldMatchList` [("1234", 15.0), ("5678", 40.0)]

    describe "toDuplicate" $ do
      it "treats transactions within 300 seconds as duplicates" $ do
        let tx  = Transaction "tx1" "Alice" 10.0 testTime "card1" Posted "1234" USD
            -- Create a transaction 200 seconds later (within threshold)
            tx' = tx { txTime = addUTCTime 200 testTime }
        toDuplicate tx `shouldBe` toDuplicate tx'
      it "distinguishes transactions more than 300 seconds apart" $ do
        let tx  = Transaction "tx1" "Alice" 10.0 testTime "card1" Posted "1234" USD
            -- Create a transaction 400 seconds later (beyond threshold)
            tx' = tx { txTime = addUTCTime 400 testTime }
        toDuplicate tx `shouldNotBe` toDuplicate tx'

    describe "parseArgs" $ do
      it "errors on incorrect number of arguments" $ do
        parseArgs [] `shouldThrow` anyException

#else
main :: IO ()
main = getArgs >>= parseArgs
#endif
